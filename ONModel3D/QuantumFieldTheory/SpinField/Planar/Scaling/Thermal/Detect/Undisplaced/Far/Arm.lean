module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Overlap.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update

/-! An envelope for the prediction of each spin across the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Far

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse
open Stress.Fixed.Construction.Mesh.Root.Pulse.Far

section

variable {β : ℝ}

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

variable {ν : Grid.Law} {r H l : ℕ} {u : Site} {η c d : ℝ}

variable (β) in
def Envelope (ν : Grid.Law) (A : ℝ) (H : ℕ) : Prop :=
  ∀ (r l : ℕ), 1 ≤ r → r ≤ H → 2*l ≤ r → ∀ u ∈ box l, ∀ (j : Fin 2) (σ : SpinConfiguration 2),
    |gibbsAverage β (box (r-1)) (Far.field u j) σ| ≤ A * unit ν r

private theorem one_site {Λ : Finset Site} {t : ℕ} (hb : 0 ≤ β)
    (hs : move u (box t) ⊆ Λ) (j : Fin 2) (σ : SpinConfiguration 2) :
    |gibbsAverage β Λ (Far.field u j) σ| ≤ Dose.arm β (box t) 0 := by
  have h (τ : SpinConfiguration 2) :
      ‖gibbsAverage β (move u (box t)) (Far.field u j) τ‖ ≤ Dose.arm β (box t) 0 := by
    have he := Infrared.Endpoint.face_bound hb (t+1) u j τ
    rw [Infrared.Endpoint.face,← integral_updateLaw] at he
    rw [Real.norm_eq_abs]
    exact he
  have hx : IsBoundedObservable (Far.field u j) := coordinate_bounded _ _
  rw [← gibbsAverage_tower hs hx]
  have hi := norm_integral_le_of_norm_le_const (μ := (updateLaw β Λ σ).toMeasure)
    (f := gibbsAverage β (move u (box t)) (Far.field u j)) (ae_of_all _ h)
  rw [Real.norm_eq_abs,probReal_univ,mul_one] at hi
  exact hi

theorem envelope (ht : Current.BoundedTwist) (hη : 0 < η) (hc : 0 < c)
    (hg : Reheat.Growth η c d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (β : ℝ) (ν : Grid.Law), Row β ν →
      ∀ H : ℕ, (H:ℝ) * Thermal.m β ≤ 1 → Envelope β ν A H := by
  obtain ⟨D,_,_,hD,_,_,_,hp⟩ := Detect.Window.Bridge.Overlap.arm_profile ht hη hc hg
  have hD' := zero_lt_one.trans_le hD
  refine ⟨D*4,by positivity,?_⟩
  intro β ν hν H hmass r l hr hrH hl u hu j σ
  have ha := (hp β ν hν H hmass).2
  let t := r-1-l
  have ht' : t ≤ r := by unfold t; omega
  have hr' : (r:ℝ) ≤ 2 * ((t:ℝ)+1) := by
    exact_mod_cast (show r ≤ 2 * (t+1) by unfold t; omega)
  have hsub := Shell.Arm.move_subset hu (show l+t ≤ r-1 by unfold t; omega)
  have htH := ht'.trans hrH
  refine (one_site hν.pos.le hsub j σ).trans ((ha t htH).trans ?_)
  rw [min_eq_left htH,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD'.le
  have hrp : 0 < (r:ℝ) := by positivity
  have hx := hν.boxSum_pos r
  unfold Equator.Window.Prediction.magnetic unit NonGaussian.Threshold.boxDensity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (div_le_div_of_nonneg_right (hν.boxSum_mono ht')
    (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrp.le hr' 3) hx.le).trans ?_
  nlinarith only [mul_nonneg hx.le (by positivity : 0 ≤ ((t:ℝ)+1)^3)]

variable {A : ℝ}

theorem Envelope.difference (h : Envelope β ν A H) (hr : 1 ≤ r) (hrH : r ≤ H) (hl : 2*l ≤ r)
    (hu : u ∈ box l) (j : Fin 2) (σ : SpinConfiguration 2) :
    |gibbsAverage β (box (r-1)) (Far.field 0 j - Far.field u j) σ| ≤ 2*A * unit ν r := by
  have h₀ := h r l hr hrH hl 0 (Displacement.origin_mem l) j σ
  have h₁ := h r l hr hrH hl u hu j σ
  have hb : IsBoundedObservable (Far.field 0 j) := coordinate_bounded _ _
  have hc : IsBoundedObservable (Far.field u j) := coordinate_bounded _ _
  let μ := updateLaw β (box (r-1)) σ
  have he : gibbsAverage β (box (r-1)) (Far.field 0 j - Far.field u j) σ =
      gibbsAverage β (box (r-1)) (Far.field 0 j) σ - gibbsAverage β (box (r-1)) (Far.field u j) σ :=
    integral_sub (hb.integrable μ) (hc.integrable μ)
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add h₀ h₁).trans_eq (by ring))

theorem Envelope.initial (h : Envelope β ν A H) (hr : 1 ≤ r) (hrH : r ≤ H) (hl : 2*l ≤ r)
    (hu : u ∈ box l) (j : Fin 2) : prediction β (Far.field 0 j - Far.field u j) r ≤ 2*A * unit ν r := by
  have hb : IsBoundedObservable (Far.field 0 j - Far.field u j) :=
    (coordinate_bounded 0 j).sub (coordinate_bounded u j)
  rw [prediction_wall hb.1]
  have hi := (bounded_update (β := β) hb (box (r-1))).integrable (freeCube β r)
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi.abs (integrable_const _) (h.difference hr hrH hl hu j)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Far
end
