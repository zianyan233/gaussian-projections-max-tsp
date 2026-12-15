module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Deterministic kernel. The Hilbert space specialization is in TourBound.
Lists retain multiplicities. The origin in each round is the current median. -/
noncomputable section
namespace TourBound
open Real

variable {V E : Type*} [NormedAddCommGroup E]

/-- Only these six facts about a pairing are used in the induction.
The public Hilbert space theorems instantiate them, rather than assuming them. -/
structure PairingLaws (E : Type*) [NormedAddCommGroup E] where
  pair : E → E → ℝ
  zero_left : ∀ z, pair 0 z = 0
  add_left : ∀ x y z, pair (x + y) z = pair x z + pair y z
  sub_right : ∀ x y z, pair x (y - z) = pair x y - pair x z
  upper : ∀ x y, pair x y ≤ ‖x‖ * ‖y‖
  parallelogram : ∀ x y : E, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)
  twice : ∀ x : E, ‖x + x‖ = 2 * ‖x‖

def total {G : Type*} [AddCommMonoid G] (f : V → G) (xs : List V) : G :=
  (xs.map f).sum

@[simp] theorem total_cons {G : Type*} [AddCommMonoid G] (f : V → G) (x : V) (xs : List V) :
    total f (x :: xs) = f x + total f xs := by simp [total]

@[simp] theorem total_append {G : Type*} [AddCommMonoid G] (f : V → G) (xs ys : List V) :
    total f (xs ++ ys) = total f xs + total f ys := by simp [total]

/-- Each path supplies exactly one endpoint to each list. -/
inductive Split : List (V × V) → List V → List V → Prop where
  | empty : Split [] [] []
  | left {ps a b} (x y : V) : Split ps a b → Split ((x,y) :: ps) (x :: a) (y :: b)
  | right {ps a b} (x y : V) : Split ps a b → Split ((x,y) :: ps) (y :: a) (x :: b)

theorem Split.flip {ps : List (V × V)} {a b} (h : Split ps a b) : Split ps b a := by
  induction h with
  | empty => exact .empty
  | left x y _ ih => exact .right x y ih
  | right x y _ ih => exact .left x y ih

theorem Split.lengths {ps : List (V × V)} {a b} (h : Split ps a b) :
    a.length = ps.length ∧ b.length = ps.length := by
  induction h with
  | empty => exact ⟨rfl, rfl⟩
  | left _ _ _ ih | right _ _ _ ih => simp [ih.1, ih.2]

theorem Split.sums {G : Type*} [AddCommMonoid G] (f : V → G)
    {ps : List (V × V)} {a b} (h : Split ps a b) :
    total f a + total f b = total (fun z : V × V => f z.1 + f z.2) ps := by
  induction h with
  | empty => simp [total]
  | left _ _ _ ih | right _ _ _ ih =>
    simp only [total_cons, ← ih]
    ac_rfl

theorem signsWith (K : PairingLaws E) (u : V → E) (hu : ∀ v, ‖u v‖ ≤ 1) (ps : List (V × V)) :
    ∃ a b, Split ps a b ∧ ‖total u a - total u b‖ ^ 2 ≤ 4 * (ps.length : ℝ) := by
  induction ps with
  | nil => exact ⟨[], [], .empty, by simp⟩
  | cons z ps ih =>
    obtain ⟨x,y⟩ := z
    obtain ⟨a,b,hab,hs⟩ := ih
    let d := total u a - total u b
    let v := u x - u y
    have hv : ‖v‖ ^ 2 ≤ 4 := by
      have hb : ‖v‖ ≤ 2 := by unfold v; linarith [norm_sub_le (u x) (u y), hu x, hu y]
      nlinarith [norm_nonneg v]
    change ‖d‖ ^ 2 ≤ _ at hs
    have hp := K.parallelogram d v
    by_cases h : ‖d + v‖ ^ 2 ≤ 4 * ((ps.length : ℝ) + 1)
    · refine ⟨x :: a, y :: b, .left _ _ hab, ?_⟩
      simp only [total_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [show u x + total u a - (u y + total u b) = d + v by unfold d v; abel]
      exact h
    · refine ⟨y :: a, x :: b, .right _ _ hab, ?_⟩
      simp only [total_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [show u y + total u a - (u x + total u b) = d - v by unfold d v; abel]
      linarith

/-- Simultaneously control the discrepancy and keep the cheaper side. -/
theorem orientWith (K : PairingLaws E) (u : V → E) (hu : ∀ v, ‖u v‖ ≤ 1) (r : V → ℝ) (ps : List (V × V)) :
    ∃ a b, Split ps a b ∧ total r b ≤ total r a ∧
      ‖total u a - total u b‖ ^ 2 ≤ 4 * (ps.length : ℝ) := by
  obtain ⟨a,b,h,hd⟩ := signsWith K u hu ps
  rcases le_total (total r b) (total r a) with hl|hl
  · exact ⟨a,b,h,hl,hd⟩
  · exact ⟨b,a,h.flip,hl,by rw [norm_sub_rev]; exact hd⟩

def cost (p : V → E) (xs : List V) (z : E) := total (fun x => ‖p x - z‖) xs

theorem cost_nonneg (p : V → E) (xs : List V) (z : E) : 0 ≤ cost p xs z := by
  induction xs with
  | nil => simp [cost, total]
  | cons x xs ih => exact add_nonneg (norm_nonneg _) ih

theorem supportWith (K : PairingLaws E) (p u : V → E) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hp : ∀ x, K.pair (u x) (p x) = ‖p x‖) (xs : List V) (z : E) :
    cost p xs 0 - cost p xs z ≤ K.pair (total u xs) z := by
  induction xs with
  | nil => simp [cost, total, K.zero_left]
  | cons x xs ih =>
    have h := (K.upper (u x) (p x - z)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hu x))
    rw [K.sub_right, hp x] at h
    simp only [cost, total_cons, sub_zero, K.add_left] at ih ⊢
    linarith

theorem displacement (p : V → E) (xs : List V) (z : E) :
    (xs.length : ℝ) * ‖z‖ ≤ cost p xs 0 + cost p xs z := by
  induction xs with
  | nil => simp [cost, total]
  | cons x xs ih =>
    have h := norm_le_norm_sub_add z (p x)
    rw [norm_sub_rev] at h
    simp only [cost, total_cons, sub_zero, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith

/-- A group with small total support vector can save little by recentering. -/
theorem stabilityWith (K : PairingLaws E) (p u : V → E) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hp : ∀ x, K.pair (u x) (p x) = ‖p x‖) (xs : List V) (z : E)
    (m : ℝ) (hm : 64 ≤ m) (hn : m - 1 ≤ xs.length)
    (hv : ‖total u xs‖ ≤ √m + 1) :
    √m * (cost p xs 0 - cost p xs z) ≤ 16/7 * cost p xs 0 := by
  have hR := cost_nonneg p xs 0
  have hs : 8 ≤ √m := Real.le_sqrt_of_sq_le (by linarith)
  have he := Real.sq_sqrt (show 0 ≤ m by linarith)
  have hconst : √m * (√m + 1) ≤ 8/7 * (m-1) := by
    nlinarith [mul_nonneg (show 0 ≤ √m - 8 by linarith) (show 0 ≤ √m + 1 by linarith)]
  rcases le_total (cost p xs z) (cost p xs 0) with hc | hc
  · have ht : (m-1) * ‖z‖ ≤ 2 * cost p xs 0 := by
      have hh := mul_le_mul_of_nonneg_right hn (norm_nonneg z)
      linarith [displacement p xs z]
    calc
      _ ≤ √m * ((√m + 1) * ‖z‖) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg m)
        exact (supportWith K p u hu hp xs z).trans ((K.upper _ _).trans
          (mul_le_mul_of_nonneg_right hv (norm_nonneg z)))
      _ = (√m * (√m + 1)) * ‖z‖ := (mul_assoc _ _ _).symm
      _ ≤ (8/7 * (m-1)) * ‖z‖ := mul_le_mul_of_nonneg_right hconst (norm_nonneg z)
      _ ≤ _ := by linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg m) (sub_nonpos.mpr hc)).trans
      (by positivity)

theorem direction_boundsWith (K : PairingLaws E) (x y w : E) (m : ℝ) (h0 : x + y + w = 0)
    (hw : ‖w‖ ≤ 2) (hd : ‖x - y‖ ^ 2 ≤ 4 * m) :
    ‖x‖ ≤ √m + 1 ∧ ‖y + w‖ ≤ √m + 1 := by
  have h : ‖x - y‖ ≤ 2 * √m := by
    have hm : 0 ≤ m := by nlinarith [sq_nonneg ‖x - y‖]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [Real.sq_sqrt hm]
  have e : x + x = (x - y) + -w := by
    rw [← eq_neg_of_add_eq_zero_left h0]
    abel
  have hl := norm_add_le (x - y) (-w)
  rw [← e, norm_neg, K.twice x] at hl
  rw [add_assoc] at h0
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg]
  constructor <;> linarith

/-- Moving the two medians independently loses at most the budget of one round.
The omitted path contributes the two slots in w, or w is empty. -/
theorem split_lossWith (K : PairingLaws E) (p u : V → E) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hp : ∀ x, K.pair (u x) (p x) = ‖p x‖)
    (a b w : List V) (m : ℝ) (hm : 64 ≤ m)
    (ha : m - 1 ≤ a.length) (hb : m - 1 ≤ b.length)
    (h0 : total u a + total u b + total u w = 0)
    (hw : ‖total u w‖ ≤ 2) (hd : ‖total u a - total u b‖ ^ 2 ≤ 4*m)
    (za zb : E) :
    √m * ((cost p a 0 + cost p (b ++ w) 0) -
      (cost p a za + cost p (b ++ w) zb)) ≤ 16/7 * (cost p a 0 + cost p (b ++ w) 0) := by
  obtain ⟨h₁,h₂⟩ := direction_boundsWith K _ _ _ _ h0 hw hd
  have hlen : m - 1 ≤ ((b ++ w).length : ℝ) := by
    rw [List.length_append, Nat.cast_add]
    exact hb.trans (le_add_of_nonneg_right (by positivity))
  rw [← total_append] at h₂
  linarith [stabilityWith K p u hu hp a za m hm ha h₁, stabilityWith K p u hu hp (b ++ w) zb m hm hlen h₂]

/-- Skipping a cheapest path and choosing the lighter residual orientation
bounds its new median cost B by q/m times the old cost. -/
theorem reserve {a b w B m q : ℝ} (hm : 0 ≤ m) (ha : b ≤ a)
    (hw : m*w ≤ (2*q-m)*(a+b+w)) (hB : B ≤ b+w) :
    m*B ≤ q*(a+b+w) := by
  nlinarith [mul_le_mul_of_nonneg_left ha hm, mul_le_mul_of_nonneg_left hB hm]

/-- One recursive step, with the lengths of the new matching and of the
subsequent joins both in units of 1/√2. -/
theorem join_step {m q M A B D R : ℝ} (hm : 64 ≤ m) (hq : 0 < q)
    (hhalf : 2*q ≤ m+1) (hM : 0 ≤ M)
    (hsplit : √m * (M - (A+B)) ≤ 16/7 * M)
    (hkeep : m * B ≤ q * M) (hmatch : A ≤ D)
    (ih : √q * (B - R) ≤ 8 * B) :
    √m * (M - (D+R)) ≤ 8 * M := by
  have hq5 : √q ≤ 5/7 * √m := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ m by linarith)]
  have hr : √m * B ≤ √q * (5/7 * M) := by
    apply le_of_mul_le_mul_left _ (show 0 < √m by exact Real.sqrt_pos.mpr (by linarith))
    have e : √m * (√m * B) = m * B := by
      rw [← mul_assoc, ← sq, Real.sq_sqrt (by linarith : 0 ≤ m)]
    rw [e]
    calc
      _ ≤ q * M := hkeep
      _ = √q * √q * M := by rw [← sq, Real.sq_sqrt hq.le]
      _ ≤ √q * (5/7 * √m) * M := by gcongr
      _ = _ := by ring
  have hi : √m * (B - R) ≤ 40/7 * M := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hq)
    linarith only [mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg m), hr]
  linarith only [hi, hsplit, mul_le_mul_of_nonneg_left hmatch (Real.sqrt_nonneg m)]

def ends (ps : List (V × V)) : List V := ps.flatMap fun z => [z.1,z.2]

theorem total_ends {G : Type*} [AddCommMonoid G] (f : V → G) (ps : List (V × V)) :
    total f (ends ps) = total (fun z : V × V => f z.1 + f z.2) ps := by
  induction ps with
  | nil => simp [ends, total]
  | cons z ps ih =>
    simpa [ends, total, add_assoc] using
        congrArg (fun x => f z.1 + (f z.2 + x)) ih

theorem account {G : Type*} [AddCommMonoid G] (f : V → G)
    {ps live skip : List (V × V)} {a b : List V}
    (he : ps.Perm (live ++ skip)) (ho : Split live a b) :
    total f (ends ps) = total f a + total f b + total f (ends skip) := by
  rw [total_ends, total_ends, ho.sums, ← total_append]
  exact (he.map _).sum_eq

theorem cheapest (f : V → ℝ) (xs : List V) (hx : xs ≠ []) :
    ∃ y ys, xs.Perm (ys ++ [y]) ∧ (xs.length : ℝ) * f y ≤ total f xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs
      exact ⟨x, [], .refl _, by simp [total]⟩
    obtain ⟨y,ys,hperm,hmin⟩ := ih h
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, total_cons]
    rcases le_total (f x) (f y) with hxy|hyx
    · refine ⟨x,xs,List.perm_append_comm (l₁ := [x]) (l₂ := xs),?_⟩
      linarith [mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg (α := ℝ) xs.length)]
    · exact ⟨y,x::ys,hperm.cons x,by linarith⟩

/-- Prepare an even number of paths. Charge a possible idle path at most
its proportional share of the cost. -/
theorem prepare (f : V → ℝ) (ps : List (V × V)) (h : 0 < ps.length) :
    ∃ live skip, ps.Perm (live ++ skip) ∧ live.length % 2 = 0 ∧ skip.length ≤ 1 ∧
    (ps.length : ℝ) * total f (ends skip) ≤ (skip.length : ℝ) * total f (ends ps) := by
  by_cases hev : ps.length % 2 = 0
  · exact ⟨ps,[],by simp,hev,by simp,by simp [ends, total]⟩
  obtain ⟨y,ys,hperm,hmin⟩ := cheapest (fun z : V × V => f z.1 + f z.2) ps
    (by intro hh; simp [hh] at h)
  have hn := hperm.length_eq
  simp only [List.length_append, List.length_cons, List.length_nil] at hn
  refine ⟨ys,[y],hperm,by omega,by simp,?_⟩
  rw [total_ends, total_ends]
  simpa [total] using hmin

theorem idle_bound (u : V → E) (hu : ∀ v, ‖u v‖ ≤ 1)
    (skip : List (V × V)) (hs : skip.length ≤ 1) : ‖total u (ends skip)‖ ≤ 2 := by
  match skip with
  | [] => simp [ends,total]
  | z :: [] =>
    simp only [ends, total, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith [norm_add_le (u z.1) (u z.2), hu z.1, hu z.2]
  | _ :: _ :: _ => simp at hs

/-- Euclidean median data in coordinates translated to the median of xs. -/
def MediansFor (K : PairingLaws E)
    (M : List V → ℝ) : Prop :=
  ∀ xs, ∃ (p u : V → E), (∀ x, ‖u x‖ ≤ 1) ∧
    (∀ x, K.pair (u x) (p x) = ‖p x‖) ∧ total u xs = 0 ∧
    M xs = cost p xs 0 ∧
    ∀ ys, M ys ≤ cost p ys 0 ∧ ∃ z, M ys = cost p ys z

/-- Interface to the geometric perfect matching lemma. J is √2 times
the maximum additional length obtainable by completing the path system.
Each matched pair joins two paths, leaving their opposite slots. -/
def Joins (M : List V → ℝ) (J : List (V × V) → ℝ) : Prop :=
  ∀ ps live skip a b, List.Perm ps (live ++ skip) → live.length % 2 = 0 →
    Split live a b → ∃ next, 2 * next.length = ps.length + skip.length ∧
      M (ends next) = M (b ++ ends skip) ∧ M a + J next ≤ J ps

/-- The deterministic estimate for any number of paths. The only geometric
inputs are the two displayed interfaces above. -/
theorem path_boundWith (K : PairingLaws E) {M : List V → ℝ} {J : List (V × V) → ℝ}
    (hmed : MediansFor K M) (hj : Joins M J) (hJ : ∀ ps, 0 ≤ J ps) (ps : List (V × V)) :
    √(ps.length : ℝ) * (M (ends ps) - J ps) ≤ 8 * M (ends ps) := by
  suffices ∀ n : ℕ, ∀ ls : List (V × V), ls.length = n →
      √(ls.length : ℝ) * (M (ends ls) - J ls) ≤ 8 * M (ends ls) from this _ ps rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ls hls
    obtain ⟨p,u,hu,hp,hzero,hM,hopt⟩ := hmed (ends ls)
    have hpos : 0 ≤ M (ends ls) := hM.symm ▸ cost_nonneg p (ends ls) 0
    by_cases hl : ls.length ≤ 64
    · have hh : √(ls.length : ℝ) ≤ 8 := Real.sqrt_le_iff.mpr
        ⟨by norm_num, by norm_num; exact_mod_cast hl⟩
      linarith [mul_le_mul_of_nonneg_right hh hpos,
        mul_nonneg (Real.sqrt_nonneg (ls.length : ℝ)) (hJ ls)]
    have hm : (64:ℝ) ≤ ls.length := by exact_mod_cast (show 64 ≤ ls.length by omega)
    let r := fun x => ‖p x‖
    obtain ⟨live,skip,hperm,he,hs,hcheap⟩ := prepare r ls (by omega)
    obtain ⟨a,b,ho,hlight,hd⟩ := orientWith K u hu r live
    obtain ⟨next,hlen,hn,hscore⟩ := hj ls live skip a b hperm he ho
    have heq := hperm.length_eq
    rw [List.length_append] at heq
    have hlt : next.length < n := by omega
    have hq : (0:ℝ) < next.length := by exact_mod_cast (show 0 < next.length by omega)
    have hn' : 2 * (next.length : ℝ) = ls.length + (skip.length : ℝ) := by exact_mod_cast hlen
    have hh : 2 * (next.length : ℝ) ≤ ls.length + (1:ℝ) := by rw [hn']; gcongr; exact_mod_cast hs
    have hr : (ls.length : ℝ) - 1 ≤ live.length := by
      rw [sub_le_iff_le_add]; exact_mod_cast (show ls.length ≤ live.length + 1 by omega)
    have hdx : ‖total u a - total u b‖ ^ 2 ≤ 4 * (ls.length : ℝ) := by
      apply hd.trans
      gcongr
      omega
    have ha := ho.lengths
    have hz := (account u hperm ho).symm.trans hzero
    obtain ⟨_,za,hza⟩ := hopt a
    obtain ⟨hb,zb,hzb⟩ := hopt (b ++ ends skip)
    have hloss := split_lossWith K p u hu hp a b (ends skip) ls.length hm
      (by rw [ha.1]; exact hr) (by rw [ha.2]; exact hr) hz (idle_bound u hu skip hs) hdx za zb
    have ht : M (ends ls) = total r a + total r b + total r (ends skip) := by
      rw [hM]; simpa [cost,r] using account (fun x => ‖p x - 0‖) hperm ho
    have hc : M (ends ls) = cost p a 0 + cost p (b ++ ends skip) 0 := by
      simpa [r,cost, add_assoc] using ht
    rw [← hc, ← hza, ← hzb, ← hn] at hloss
    have hkeep : (ls.length : ℝ) * M (ends next) ≤ (next.length : ℝ) * M (ends ls) := by
      rw [ht,hn]
      apply reserve (by positivity) hlight
      · rw [show 2 * (next.length : ℝ) - ls.length = skip.length by linarith, ← ht]
        simpa [hM,cost,r] using hcheap
      · simpa [cost,r] using hb
    have hrec := ih _ hlt next rfl
    have hstep := join_step hm hq hh hpos hloss hkeep (le_refl (M a)) hrec
    linarith only [hstep, mul_le_mul_of_nonneg_left hscore (Real.sqrt_nonneg (ls.length : ℝ))]

/-- Final comparison in the large input regime. S is the star cost,
T the original tour optimum and U the projected optimum. -/
theorem compare_star {m ε S T U : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hbig : 32 ≤ √m * ε)
    (hbound : √m * (2*S - √2*T) ≤ 8 * (2*S))
    (hstar : U ≤ (1 + ε/4) * (2*S)) : U ≤ (√2 + ε) * T := by
  have hm : 0 < √m := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h he.le]
  have h : (1 - ε/4) * (2*S) ≤ √2*T := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hbound, mul_le_mul_of_nonneg_right hbig hS]
  have hrt : √2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hk : (1 + ε/4)*√2 ≤ (1 - ε/4)*(√2 + ε) := by
    linarith [mul_le_mul_of_nonneg_left hrt he.le, mul_le_mul_of_nonneg_left he' he.le]
  apply le_of_mul_le_mul_left _ (show 0 < 1 - ε/4 by linarith)
  linarith only [mul_le_mul_of_nonneg_left hstar (show 0 ≤ 1 - ε/4 by linarith),
    mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + ε/4 by linarith), mul_le_mul_of_nonneg_right hk hT]

/-- The two deterministic regimes on the fixed-family concentration events. -/
theorem projection_coreWith (K : PairingLaws E) {M : List V → ℝ} {J : List (V × V) → ℝ}
    (hmed : MediansFor K M) (hj : Joins M J) (hJ : ∀ ps, 0 ≤ J ps) (ps : List (V × V))
    {ε S T U : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hstart : M (ends ps) = 2*S) (hopt : J ps = √2*T)
    (hlower : (1 - ε/4)*T ≤ U)
    (hlarge : 32 ≤ √(ps.length : ℝ) * ε → U ≤ (1 + ε/4) * (2*S))
    (hsmall : √(ps.length : ℝ) * ε < 32 → U ≤ 5/4 * T) :
    T ≤ (√2 + ε) * U ∧ U ≤ (√2 + ε) * T := by
  have hrt : 4/3 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  constructor
  · have hl : 3/4*T ≤ U := by linarith [mul_le_mul_of_nonneg_right he' hT]
    have hU : 0 ≤ U := by linarith
    linarith [mul_le_mul_of_nonneg_right (show 4/3 ≤ √2 + ε by linarith) hU]
  rcases le_or_gt 32 (√(ps.length : ℝ) * ε) with hb|hb
  · have h := path_boundWith K hmed hj hJ ps
    rw [hstart,hopt] at h
    exact compare_star he he' hS hT hb h (hlarge hb)
  · exact (hsmall hb).trans (mul_le_mul_of_nonneg_right (by linarith) hT)

end TourBound
