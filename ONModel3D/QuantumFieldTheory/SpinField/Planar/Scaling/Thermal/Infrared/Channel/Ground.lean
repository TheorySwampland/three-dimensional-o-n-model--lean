module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Gap

/-! The endpoint projection scales exactly at the singlet floor. This
identification uses a squeezed heat norm and remains valid if the
floor has no atom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel

open Critical
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Filter MeasureTheory Stress Stress.Geometry
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit position position_radius
  antipodal vacuum order doublet shot)
open Crossing.Mobius (frame point point_injective Interior)
open Trigonometric (Equivariant)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t s e : ℝ} {x : Point 2} {z : ℂ} {P : FieldLaw 2}
    {S : LatticeFamily}

variable (h : Dose.Leg.Geometry K Δ) {u : Magnetic K Δ} {p : ℝ}

theorem project_flow (p : ℝ) (hs : UnitRadius s) (u : Magnetic K Δ) :
    Energy.cut h.conformal h.bounded p (flow (magneticExtension K) Δ s u) =
      flow (magneticExtension K) Δ s (Energy.cut h.conformal h.bounded p u) := by
  let _ : CompleteSpace ↥(Radial.Band (magneticExtension K) Δ p) :=
    (Spin.closed_band h.conformal h.bounded p).completeSpace_coe
  unfold Energy.cut
  exact Energy.commute_projection _ _ (flow_symm h.conformal h.bounded hs)
    (band_invariant h.conformal h.bounded hs p) (band_invariant h.conformal h.bounded hs p) u

theorem project_eigen (he : 0 < e)
    (hu : ∀ b < e, u ∈ (Radial.Band (magneticExtension K) Δ b)ᗮ) :
    Eigen (magneticExtension K) Δ e (Energy.cut h.conformal h.bounded e u) := by
  let v := Energy.cut h.conformal h.bounded e u
  have hb (b : ℝ) (hb : b < e) : v ∈ (Radial.Band (magneticExtension K) Δ b)ᗮ := by
    have hz := (Radial.Band (magneticExtension K) Δ b)ᗮ.sub_mem (hu b hb)
      (Submodule.orthogonal_le (band_mono hb.le) (Energy.cut_perp h.conformal h.bounded e u))
    rwa [sub_sub_cancel] at hz
  intro s hs
  have ht : Tendsto (fun b : ℝ => ((s^b)^2 - (s^e)^2) * ‖v‖^2) (𝓝[<] e) (𝓝 0) := by
    have hh := (Real.continuous_const_rpow hs.1.ne').tendsto e
    have hh' : Tendsto (fun b : ℝ => ((s^b)^2 - (s^e)^2) * ‖v‖^2) (𝓝[<] e)
        (𝓝 (((s^e)^2 - (s^e)^2) * ‖v‖^2)) :=
      (((hh.pow 2).sub_const ((s^e)^2)).mul_const (‖v‖^2)).mono_left nhdsWithin_le_nhds
    simpa only [sub_self,zero_mul] using hh'
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm (ge_of_tendsto ht ?_) (sq_nonneg _)
  filter_upwards [Ioo_mem_nhdsLT he] with a ha
  exact Energy.norm_bound h.conformal h.bounded hs ha.1.le
    (Energy.cut_mem h.conformal h.bounded e u) (hb a ha.2)

def ground (e : ℝ) : Magnetic K Δ :=
  ((1/2:ℝ)^e)⁻¹ • Energy.cut h.conformal h.bounded e (shot K Δ (1/2) unitAxis)

theorem ground_eigen (he : 0 < e) (hf : Floor K Δ e) :
    Eigen (magneticExtension K) Δ e (ground h e) := by
  intro r hr
  rw [ground,map_smul,project_eigen h he (hf _ (by norm_num) (by norm_num)) r hr,smul_comm]

theorem scale_project (he : 0 < e) (hf : Floor K Δ e) (hs : UnitRadius s)
    (ht : 0 < t) (hu : t < 1) :
    Energy.cut h.conformal h.bounded e (shot K Δ (s*t) unitAxis) =
      s^e • Energy.cut h.conformal h.bounded e (shot K Δ t unitAxis) := by
  rw [shot_eq K Δ (mul_pos hs.1 ht) axis_unit,← vector_flow h ht hu hs axis_unit,
    ← shot_eq K Δ ht axis_unit,project_flow h _ hs,project_eigen h he (hf t ht hu) s hs]

theorem project (he : 0 < e) (hf : Floor K Δ e) (ht : 0 < t) (hu : t < 1) :
    Energy.cut h.conformal h.bounded e (shot K Δ t unitAxis) = t^e • ground h e := by
  have hs : UnitRadius (1/2) := ⟨by norm_num,by norm_num⟩
  have hh := scale_project h he hf hs ht hu
  rw [mul_comm,scale_project h he hf ⟨ht,hu.le⟩ hs.1 (by norm_num)] at hh
  rw [ground,smul_comm,hh,inv_smul_smul₀ (Real.rpow_pos_of_pos hs.1 e).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
