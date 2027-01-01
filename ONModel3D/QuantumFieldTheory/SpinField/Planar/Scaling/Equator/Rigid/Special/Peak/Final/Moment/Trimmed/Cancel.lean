module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Belt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Subtract on the common part of the two gates and pay for the
separated sites independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}
open Source.Expansion (affine)
open Source.Insertion (coefficient)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

variable {R E ℓ M H U Z α L q B l e : ℝ} {z : Site} {n j m k : ℕ}
    {c x : Point 2}

theorem cancel {T S : Site → ℝ}
    (hl : 0 < ℓ) (hw : ℓ ≤ w.L) (hr : 1 ≤ R*exp F.t) (hc : 0 ≤ C)
    (ht : ∀ z, Trim.useAt F w i R⁻¹ R z → ℓ < ‖F.position z‖ → |T z| ≤ C)
    (hs : ∀ z, Trim.useAt F (shrink w ℓ) i R⁻¹ R z → ℓ < ‖F.position z‖ → |S z| ≤ C)
    (he : ∀ z, Trim.useAt F w i R⁻¹ R z → ‖F.position z‖ ≤ ℓ → |T z - S z| ≤ C) :
    |between F w i T R - between F (shrink w ℓ) i S R| ≤ 27*9^3*R^4*(3*C) := by
  let P : Site → Prop := fun z => ‖F.position z‖ ≤ ℓ
  let Z := Trim.belt F w i R⁻¹ R
  let Z' := Trim.belt F (shrink w ℓ) i R⁻¹ R
  let : DecidablePred P := fun z => inferInstanceAs (Decidable (‖F.position z‖ ≤ ℓ))
  have h₁ := piece (T := T) (i := i) (w := w) (P := fun z => ¬P z)
    hr hc (fun z hz h => ht z hz (lt_of_not_ge h))
  have h₂ := piece (T := S) (i := i) (w := shrink w ℓ) (P := fun z => ¬P z)
    hr hc (fun z hz h => hs z hz (lt_of_not_ge h))
  have h₃ := piece (T := fun z => T z-S z) (i := i) (w := w) (P := P) hr hc he
  have h₄ : (∑ z ∈ Z.filter P, term F w i T z) -
      (∑ z ∈ Z'.filter P, term F (shrink w ℓ) i S z) =
      ∑ z ∈ Z.filter P, term F w i (fun y => T y-S y) z := by
    rw [← (show Z.filter P = Z'.filter P from same hl hw F R i),← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [term,term,term,mul_sub,common hl hw (show ‖F.position z‖ ≤ ℓ from
      (Finset.mem_filter.mp hz).2)]
    rfl
  unfold between
  rw [← Finset.sum_filter_add_sum_filter_not Z P,← Finset.sum_filter_add_sum_filter_not Z' P,
    add_sub_add_comm,h₄]
  exact (abs_add_le ..).trans ((add_le_add h₃ ((abs_sub ..).trans
    (add_le_add h₁ h₂))).trans_eq (by ring))

theorem cancel_three {T S : Site → ℝ}
    (hl : 0 < ℓ) (hw : ℓ ≤ w.L) (hr : 1 ≤ R*exp F.t) (hR : 1 ≤ R) (hc : 0 ≤ C)
    (ht : ∀ z, Trim.useAt F w i R⁻¹ R z → ℓ < ‖F.position z‖ → |T z| ≤ C)
    (hs : ∀ z, Trim.useAt F (shrink w ℓ) i R⁻¹ R z → ℓ < ‖F.position z‖ → |S z| ≤ C)
    (he : ∀ z, Trim.useAt F w i R⁻¹ R z → ‖F.position z‖ ≤ ℓ → |T z - S z| ≤ C)
    (h₁ : |Trim.integral F w (Trim.early F R⁻¹ 1) i T| ≤ D)
    (h₂ : |Trim.integral F (shrink w ℓ) (Trim.early F R⁻¹ 1) i S| ≤ D)
    (h₃ : |Trim.integral F w (Trim.late F R 1) i T| ≤ E)
    (h₄ : |Trim.integral F (shrink w ℓ) (Trim.late F R 1) i S| ≤ E) :
    |Trim.integral F w 1 i T - Trim.integral F (shrink w ℓ) 1 i S| ≤
      27*9^3*R^4*(3*C)+2*D+2*E := by
  rw [split hR,split hR,add_sub_add_comm,add_sub_add_comm]
  refine (abs_add_le ..).trans ?_
  rw [two_mul,two_mul]
  exact add_le_add ((abs_add_le ..).trans (add_le_add (cancel hl hw hr hc ht hs he)
    ((abs_sub ..).trans (add_le_add h₁ h₂)))) ((abs_sub ..).trans (add_le_add h₃ h₄))

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
