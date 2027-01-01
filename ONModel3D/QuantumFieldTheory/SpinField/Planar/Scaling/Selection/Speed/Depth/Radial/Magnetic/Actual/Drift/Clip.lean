module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Contrast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A clipped row may depend on the choice of origin. On
a bounded shift its translation defect is controlled by the
high-order contrast of the two actual laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono)
open Translate (place)
open Offset
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A] [BorelSpace A]
    {b k j B H n m d N M r o : ℕ} {P Q : Letters A} {F G : Reverse.Row A N}
    {c δ ε C D T : ℝ} {v : Site}

open Update.Clip (actual Contrast)
open Reverse (Cost)
variable {hp : ∀ S x, 0 < entries P S x} {hq : ∀ S x, 0 < entries Q S x}
    {a : ℕ} {y : ℝ}
local notation "Z" => Ray.clipped P Q hq N

omit [Nonempty A] in
theorem moved (hh : Homogeneous Q) (hv : v ∈ box m)
    (h : m+n ≤ N) (hf : τ v (box n) ⊆ box N)
    (f : Test A n) (hc : Cost Q k a C F) (hk : 0 < k)
    (hq : ∀ S x, 0 < entries Q S x) :
    |F (place hf f)| ≤ C*(1+((m+n:ℕ):ℝ))^a*normAt Q k f := by
  have ht := hc.bound _ h (place (move_inside hv (le_refl (m+n))) f)
  rwa [Translate.lift_place,Translate.norm_place hq hh hk] at ht

theorem clip_bias (hP : Homogeneous P) (hQ : Homogeneous Q)
    (hr : Contrast hp hq a y) (hv : v ∈ box m) (h : m+n ≤ N)
    (hf : τ v (box n) ⊆ box N)
    (f : Test A n) (h₁ : ∀ x, |f x| ≤ 1) :
    |Z (place hf f) - (Update.average hp n f - Update.average hq n f)| ≤
      y*(1+((m+n:ℕ):ℝ))^a := by
  have ht := hr.near N _ h (place (move_inside hv (le_refl (m+n))) f) (fun _ => h₁ _)
  rw [Translate.lift_place,actual,LinearMap.add_apply,
    mean_place _ hQ,mean_place _ hP] at ht
  exact le_trans (le_of_eq (congrArg abs (by ring))) ht

theorem clipped (hP : Homogeneous P) (hQ : Homogeneous Q)
    (hr : Contrast hp hq a y) (hD : 0 < D) (hy : D*y ≤ D⁻¹)
    (hv : v ∈ box m) (h : m+n ≤ N)
    (hf : τ v (box n) ⊆ box N) (h₀ : τ 0 (box n) ⊆ box N)
    (f : Test A n) :
    |Z (place hf f) - Z (place h₀ f)| ≤
      14*(1+((m+n:ℕ):ℝ))^a*D⁻¹*normAt Q 4 f := by
  let G : Reverse.Row A n := (Z).comp (place hf) - (Z).comp (place h₀)
  let B := (1+((m+n:ℕ):ℝ))^a
  have he (f : Test A n) (h₁ : ∀ x, |f x| ≤ 1) : |G f| ≤ 2*(y*B) := by
    rw [two_mul]
    have h₂ := clip_bias hP hQ hr hv h hf f h₁
    have h₃ := clip_bias hP hQ hr (origin _) h h₀ f h₁
    rw [abs_sub_comm] at h₃
    exact (abs_sub_le _ _ _).trans (add_le_add h₂ h₃)
  have hp' (f : Test A n) : |G f| ≤ 12*B*normAt Q 2 f := by
    have h₂ := moved hQ hv h hf f (hr.price N) two_pos hq
    have h₃ := moved hQ (origin _) h h₀ f (hr.price N) two_pos hq
    refine (abs_sub _ _).trans ((add_le_add h₂ h₃).trans_eq ?_)
    unfold B
    ring
  refine (interpolate hq hD (by unfold B; positivity) he hp' f).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (normAt_nonneg ..)
  change D*(2*(y*B))+12*B*D⁻¹ ≤ 14*B*D⁻¹
  linarith only [mul_le_mul_of_nonneg_right hy (by unfold B; positivity : 0 ≤ B)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
