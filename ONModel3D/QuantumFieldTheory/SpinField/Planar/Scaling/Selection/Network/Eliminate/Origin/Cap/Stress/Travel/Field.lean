module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Global.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! In physical coordinates the blended field vanishes in the inner ball,
agrees with the special conformal field outside the shell, and is constant
near each stored stress position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Travel

open QFTInfra.Foundation QFTInfra.CFT Filter
open Thermal.Exclusion.Delete.Exterior
open Shell (Slots Valid region velocity)
open Shell.Flow (Ready shear chart)
open Planar.Stress.Multiple.Expansion.Window (Block)
open scoped Topology ContDiff

variable {R ρ t Δ : ℝ} {u : Slots} {b : Block} {n : ℕ} {y : Point 2}

open Shell.Flow (total inner_fixed fixed velocity_smooth killing)
open Cap.Flow (rigid drift blend_far)

def field (R : ℝ) (u : Slots) (ρ t : ℝ) (y : Point 2) : Point 2 :=
  R • rigid (Packing.sites u) ρ t (R⁻¹ • y)

def rates (Δ R : ℝ) (u : Slots) (ρ : ℝ) (x : Config 2 n) : Fin (u.length+n) → ℝ :=
  Fin.append (0 : Fin u.length → ℝ) (fun k => primaryRate Δ (velocity (ρ*R)) (x k))

theorem field_smooth (hr : Ready ρ t) (R : ℝ) (u : Slots) : ContDiff ℝ ∞ (field R u ρ t) :=
  ((Cap.Flow.rigid_smooth hr (Packing.sites u)).comp (contDiff_id.const_smul R⁻¹)).const_smul R

private theorem off_shell (hr : Ready ρ t) (hu : Valid u)
    (hy : ‖y‖ ≤ 30 ∨ 90 ≤ ‖y‖) :
    rigid (Packing.sites u) ρ t y = Shell.base y • velocity ρ y := by
  have he : total (t*ρ⁻¹) y = y := by
    rcases hy with h|h
    · exact inner_fixed (by linarith only [h]) _
    · exact fixed h _
  have hi := hr.close.left y
  rw [he] at hi
  rw [rigid, Function.comp_apply, hi, blend_far, drift, he]
  intro x hx
  have hs := hu.2 x hx
  have hd : Packing.radius (Packing.sites u) x ≤ 1 := Packing.gap_le_one _ _
  rcases hy with h|h
  · have := norm_le_norm_sub_add x y
    rw [← dist_eq_norm, dist_comm] at this
    linarith only [this,h,hs.1,hd]
  · have := norm_le_norm_sub_add y x
    rw [← dist_eq_norm] at this
    linarith only [this,h,hs.2,hd]

private theorem velocity_scale (hR : 0 < R) (ρ : ℝ) (y : Point 2) :
    R • velocity ρ y = velocity (ρ*R) (R • y) := by
  ext a
  simp only [velocity,Pi.smul_apply,smul_eq_mul,
    Planar.Stress.Fixed.Gap.Visitor.Global.special_scale hR, mul_inv_rev]
  field_simp

private theorem field_small (hR : 0 < R) (hr : Ready ρ t) (hu : Valid u)
    (hy : ‖y‖ < 30*R) : field R u ρ t y = 0 := by
  have h : ‖R⁻¹ • y‖ ≤ 30 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, inv_mul_le_iff₀ hR, mul_comm]
    exact hy.le
  rw [field, off_shell hr hu (.inl h), Shell.base_inner (by linarith only [h]), zero_smul, smul_zero]

theorem field_outer (hR : 0 < R) (hr : Ready ρ t) (hu : Valid u)
    (y : Point 2) (hy : 100*R < ‖y‖) :
    field R u ρ t y = velocity (ρ*R) y := by
  have h : 90 ≤ ‖R⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, le_inv_mul_iff₀ hR]
    linarith only [hy,hR]
  rw [field, off_shell hr hu (.inr h), Shell.base_outer (by linarith only [h]), one_smul,
    velocity_scale hR, smul_inv_smul₀ hR.ne']

theorem field_site (hR : 0 < R) (hr : Ready ρ t) (hu : Valid u) (i : Fin u.length) :
    field R u ρ t =ᶠ[𝓝 (Window.centre R u ρ t i)] fun _ =>
      R • Shell.base (Window.point u i) • velocity ρ (chart ρ t (Window.point u i)) := by
  have ht := ((continuous_id (X := Point 2)).const_smul R⁻¹).tendsto (Window.centre R u ρ t i)
  simp only [Window.centre, Pi.smul_apply, id_eq, inv_smul_smul₀ hR.ne'] at ht
  exact (ht.eventually (Cap.Flow.rigid_site hr (Window.point_mem u i)
    (hu.2 _ (Window.point_mem u i)))).mono fun _ h => congrArg (R • ·) h

theorem field_motion (hR : 0 < R) (hr : Ready ρ t) (hu : Valid u)
    (b : Block) {x : Config 2 b.n} (hx : Free₀ (128*R) x) :
    Flux.Motion R Δ (Window.marks u b) (Window.config R u ρ t x)
      (field R u ρ t) (rates Δ R u ρ x) := by
  refine ⟨field_smooth hr _ _,?_,?_⟩
  · intro y hy
    have hv : ‖y‖ ≤ 10*R := not_lt.mp hy
    exact ((continuous_norm.tendsto y).eventually_lt_const
      (show ‖y‖ < 30*R by linarith only [hv,hR])).mono fun _ hz => field_small hR hr hu hz
  · intro i
    cases i using Fin.addCases with
    | left j =>
      simp only [Window.marks,Window.config,rates,Fin.append_left,Pi.zero_apply]
      exact ⟨_,.entry _ _,field_site hR hr hu j⟩
    | right j =>
      simp only [Window.marks,Window.config,rates,Fin.append_right]
      have hh : 10*(128*R) < ‖x j‖ := hx.2 j
      refine ⟨_,.magnetic _ _ (velocity_smooth _) (killing _),?_⟩
      exact ((continuous_norm.tendsto (x j)).eventually_const_lt
        (show 100*R < ‖x j‖ by linarith only [hh,hR])).mono (field_outer hR hr hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Travel
end
