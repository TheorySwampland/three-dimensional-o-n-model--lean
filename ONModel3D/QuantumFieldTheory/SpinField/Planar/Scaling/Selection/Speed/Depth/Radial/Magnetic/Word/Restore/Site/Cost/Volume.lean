module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer a geometric cost from the survey to its original family. Each active small ball lies inside the corresponding enlarged family ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Cost

open MeasureTheory Set Metric Network
open QFTInfra.Foundation (Point radius)
open Network.Volume (balls mass density omega dist_center mass_finite omega_scale)
open scoped Classical

variable {I J : Type} {z : I → Point 2} {s : I → ℝ} {y : J → Point 2} {r : J → ℝ}
    {D H : ℝ}

def Covered (z : I → Point 2) (s : I → ℝ) (y : J → Point 2) (r : J → ℝ) (H : ℝ) :=
  ∀ i, ∃ j, r j ≤ H*s i ∧ radius (z i-y j) ≤ H*s i

theorem Covered.subset (h : Covered z s y r H) (hH : 0 ≤ H) {u : ℝ} (hu : 0 ≤ u) :
    balls z s u ⊆ balls y r ((H+1)*u) := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj,hh⟩ := h i
  have hm := mul_le_mul_of_nonneg_left hi hH
  refine mem_iUnion.mpr ⟨j,by linarith only [hj,hm,hu],?_⟩
  rw [← dist_center] at hh
  rw [mem_ball] at hx ⊢
  linarith only [dist_triangle x (Volume.center (z i)) (Volume.center (y j)),hx,hh,hm]

variable [Fintype J]

theorem Covered.density (h : Covered z s y r H) (hH : 0 ≤ H) {u : ℝ} (hu : 0 < u) :
    Volume.density (fun i => (H+1) • z i) (fun i => (H+1)*s i) u ≤
      (H+1)^3 * Volume.density y r u := by
  let v := u/(H+1)
  have hp : 0 < H+1 := by positivity
  have he : u = (H+1)*v := (mul_div_cancel₀ _ hp.ne').symm
  have hm : mass z s v ≤ mass y r ((H+1)*v) :=
    measureReal_mono (h.subset hH (div_nonneg hu.le hp.le)) (mass_finite _ _ _).ne
  rw [Volume.density,Volume.density,he,Volume.mass_scale z s hp,
    ← mul_div_assoc ((H+1)^3) (mass y r ((H+1)*v)) (((H+1)*v)^4)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (pow_nonneg hp.le _))
    (by positivity)

theorem Covered.omega [Fintype I] (h : Covered z s y r H) (hH : 0 ≤ H)
    (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i) (hD : 0 ≤ D) :
    Volume.omega z s D ≤ (H+1)^3 * Volume.omega y r ((H+1)*D) := by
  have hp : 0 < H+1 := by positivity
  rw [← omega_scale z s hp hD,Volume.omega,Volume.omega,← integral_const_mul]
  exact setIntegral_mono_on (Volume.integrable _ _ _ (fun i => mul_pos hp (hs i)))
    ((Volume.integrable y r _ hr).const_mul _) measurableSet_Ioc (fun _ hu => h.density hH hu.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Cost
end
