module

public import TourKernel
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-! Euclidean specialization of the deterministic pairing kernel. -/
noncomputable section
namespace TourBound
open Real

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Discharge all six laws using the real inner product. -/
def hilbertLaws (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    PairingLaws E where
  pair x y := inner ℝ x y
  zero_left z := inner_zero_left (𝕜 := ℝ) z
  add_left x y z := inner_add_left (𝕜 := ℝ) x y z
  sub_right x y z := inner_sub_right (𝕜 := ℝ) x y z
  upper x y := real_inner_le_norm x y
  parallelogram x y := parallelogram_law_with_norm ℝ x y
  twice x := by
    rw [show x + x = (2 : ℝ) • x by rw [two_smul], norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two)]

/-- Euclidean median data in coordinates translated to the median of xs. -/
def Medians (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : List V → ℝ) : Prop :=
  ∀ xs, ∃ (p u : V → E), (∀ x, ‖u x‖ ≤ 1) ∧
    (∀ x, inner ℝ (u x) (p x) = ‖p x‖) ∧ total u xs = 0 ∧
    M xs = cost p xs 0 ∧
    ∀ ys, M ys ≤ cost p ys 0 ∧ ∃ z, M ys = cost p ys z

theorem signs (u : V → E) (hu : ∀ v, ‖u v‖ ≤ 1) (ps : List (V × V)) :
    ∃ a b, Split ps a b ∧ ‖total u a - total u b‖ ^ 2 ≤ 4 * (ps.length : ℝ) :=
  signsWith (hilbertLaws E) u hu ps

theorem orient (u : V → E) (hu : ∀ v, ‖u v‖ ≤ 1) (r : V → ℝ) (ps : List (V × V)) :
    ∃ a b, Split ps a b ∧ total r b ≤ total r a ∧
      ‖total u a - total u b‖ ^ 2 ≤ 4 * (ps.length : ℝ) :=
  orientWith (hilbertLaws E) u hu r ps

theorem support (p u : V → E) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hp : ∀ x, inner ℝ (u x) (p x) = ‖p x‖) (xs : List V) (z : E) :
    cost p xs 0 - cost p xs z ≤ inner ℝ (total u xs) z :=
  supportWith (hilbertLaws E) p u hu hp xs z

theorem stability (p u : V → E) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hp : ∀ x, inner ℝ (u x) (p x) = ‖p x‖) (xs : List V) (z : E)
    (m : ℝ) (hm : 64 ≤ m) (hn : m - 1 ≤ xs.length)
    (hv : ‖total u xs‖ ≤ √m + 1) :
    √m * (cost p xs 0 - cost p xs z) ≤ 16/7 * cost p xs 0 :=
  stabilityWith (hilbertLaws E) p u hu hp xs z m hm hn hv

theorem direction_bounds (x y w : E) (m : ℝ) (h0 : x + y + w = 0)
    (hw : ‖w‖ ≤ 2) (hd : ‖x - y‖ ^ 2 ≤ 4 * m) :
    ‖x‖ ≤ √m + 1 ∧ ‖y + w‖ ≤ √m + 1 :=
  direction_boundsWith (hilbertLaws E) x y w m h0 hw hd

theorem split_loss (p u : V → E) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hp : ∀ x, inner ℝ (u x) (p x) = ‖p x‖)
    (a b w : List V) (m : ℝ) (hm : 64 ≤ m)
    (ha : m - 1 ≤ a.length) (hb : m - 1 ≤ b.length)
    (h0 : total u a + total u b + total u w = 0)
    (hw : ‖total u w‖ ≤ 2) (hd : ‖total u a - total u b‖ ^ 2 ≤ 4*m)
    (za zb : E) :
    √m * ((cost p a 0 + cost p (b ++ w) 0) -
      (cost p a za + cost p (b ++ w) zb)) ≤ 16/7 * (cost p a 0 + cost p (b ++ w) 0) :=
  split_lossWith (hilbertLaws E) p u hu hp a b w m hm ha hb h0 hw hd za zb

theorem path_bound {M : List V → ℝ} {J : List (V × V) → ℝ}
    (hmed : Medians E M) (hj : Joins M J) (hJ : ∀ ps, 0 ≤ J ps) (ps : List (V × V)) :
    √(ps.length : ℝ) * (M (ends ps) - J ps) ≤ 8 * M (ends ps) :=
  path_boundWith (hilbertLaws E) hmed hj hJ ps

theorem projection_core {M : List V → ℝ} {J : List (V × V) → ℝ}
    (hmed : Medians E M) (hj : Joins M J) (hJ : ∀ ps, 0 ≤ J ps) (ps : List (V × V))
    {ε S T U : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hstart : M (ends ps) = 2*S) (hopt : J ps = √2*T)
    (hlower : (1 - ε/4)*T ≤ U)
    (hlarge : 32 ≤ √(ps.length : ℝ) * ε → U ≤ (1 + ε/4) * (2*S))
    (hsmall : √(ps.length : ℝ) * ε < 32 → U ≤ 5/4 * T) :
    T ≤ (√2 + ε) * U ∧ U ≤ (√2 + ε) * T :=
  projection_coreWith (hilbertLaws E) hmed hj hJ ps he he' hS hT hstart hopt hlower hlarge hsmall

end TourBound
