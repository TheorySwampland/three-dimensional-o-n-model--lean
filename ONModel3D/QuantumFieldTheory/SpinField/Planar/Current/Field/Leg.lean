module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Ghost
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Circle

/-! One real field leg at a charge-two insertion. Its cosine moment is
the sum of the independent contribution, the longitudinal covariance
and the mixed sine correlation, all nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (tilt gap level mean_level continuous_tilt)
open FixedCenter.Large.Temperature (two)
open FixedCenter.Large.Plane (re_points im_points)
open Average.Rotor (X Y continuous_X continuous_Y)
open scoped Topology InnerProductSpace

variable {h : ℝ} {L : Side}

/-- The real part of ⟨z₀² z̄ₓ⟩ in the selected field. -/
def leg (h : ℝ) (x : Site) : ℝ := harmonic h * magnet h + response h x + mixed h x

theorem leg_integral (h : ℝ) (x : Site) :
    leg h x = ∫ σ, second 0 σ * X x σ + 2 * (X 0 σ * Y 0 σ * Y x σ) ∂(state h).toMeasure := by
  have h₁ := (continuous_second (0 : Site)).fun_mul (continuous_X x)
  have h₂ := (((continuous_X 0).fun_mul (continuous_Y 0)).fun_mul (continuous_Y x)).const_mul 2
  rw [integral_add (h₁.integrable_of_hasCompactSupport (.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (.of_compactSpace _)), integral_const_mul,
    leg,response,mixed,add_sub_cancel]

private theorem periodic_moment (L : Side) (hh : 0 ≤ h) :
    (rotor L hh).moment 0 2 = gap (N := 2) betaChi (project L) 0 1 h := by
  rw [Average.Rotor.moment,sq]
  change (rotor L hh).mixed 0 0 = _
  rw [Average.Rotor.mixed_charge,rotor_spin]
  exact second_mean L h

private theorem periodic_level (L : Side) (hh : 0 ≤ h) :
    (rotor L hh).moment 0 1 = level (N := 2) betaChi (project L) 0 h := by
  rw [Average.Rotor.moment_one,rotor_spin]
  exact mean_level betaChi (project L) 0 h 0

private theorem periodic_ordinary (hh : 0 ≤ h) (z : Cube L) :
    (rotor L hh).read (XY.evaluation 0 / XY.evaluation z) =
      two (N := 2) betaChi (project L) 0 h z := by
  rw [two,FixedCenter.Large.Temperature.mean_inner_eq _ _ _ (a := 1) (by decide),
    Average.Rotor.read, XY.fourier_eq]
  rfl

private theorem periodic_leg (hh : 0 ≤ h) (z : Cube L) :
    (rotor L hh).read (XY.evaluation 0 ^ 2 / XY.evaluation z) =
      gap (N := 2) betaChi (project L) 0 1 h * level (N := 2) betaChi (project L) 0 h +
        periodicResponse L h z + periodicMixed L h z := by
  have him (a : Circle) : XY.im (a * a) = 2 * (XY.re a * XY.im a) := by
    change (a.val * a.val).im = 2 * (a.val.re * a.val.im)
    rw [Complex.mul_im]
    ring
  have he : (fun σ : Cube L → Spin 2 =>
      XY.re ((XY.evaluation 0 ^ 2 / XY.evaluation z : XY.Charge (Cube L)) (XY.points (Cube L) σ))) =
      fun σ => second 0 σ * X z σ + 2 * (X 0 σ * Y 0 σ * Y z σ) := by
    funext σ
    change XY.re ((XY.points (Cube L) σ 0)^2 / XY.points (Cube L) σ z) = _
    rw [sq,XY.real_div,him,XY.real_mul,re_points,im_points,re_points,im_points,
      second,Probe.charge_pair]
    unfold X Y
    ring
  have hc := (continuous_second (0 : Cube L)).fun_mul (continuous_X z)
  have hd := (((continuous_X 0).fun_mul (continuous_Y 0)).fun_mul (continuous_Y z)).const_mul 2
  rw [Average.Rotor.read_spin,rotor_spin,he,
    LayerBridge.Capacity.mean_add _ hc hd (continuous_tilt ..),
    LayerBridge.Capacity.mean_const_mul,periodicResponse,LeeYang.covariance,second_mean,
    show X z = fun σ => (σ z).val 0 from rfl,mean_level,periodicMixed]
  ring

theorem two_limit (hh : 0 < h) (x : Site) :
    Tendsto (fun L : Side => two (N := 2) betaChi (project L) 0 h (project L x))
      atTop (𝓝 (twoPoint (state h) x)) :=
  reading_limit hh x (fun a b => ⟪a.val,b.val⟫_ℝ) (PhaseDiagram.continuous_spin_inner 2 0 x)

theorem field_comparison (hh : 0 < h) (x : Site) :
    harmonic h * twoPoint (state h) x ≤ 2 * magnet h * leg h x ∧
    leg h x ≤ magnet h * twoPoint (state h) x := by
  have hm := Kernel.tendsto_magnetization (N := 2) (i := 0) (by decide) betaChi_pos hh 0
  have hleg := (((harmonic_limit hh).mul hm).add (response_limit hh x)).add (mixed_limit hh x)
  constructor
  · refine le_of_tendsto_of_tendsto' ((harmonic_limit hh).mul (two_limit hh x))
      ((hm.const_mul 2).mul hleg) fun L => ?_
    have ht := Ghost.triangle (rotor L hh.le) 0 (project L x)
    rw [periodic_moment,periodic_level,periodic_ordinary,periodic_leg] at ht
    exact ht
  · refine le_of_tendsto_of_tendsto' hleg (hm.mul (two_limit hh x)) fun L => ?_
    have ht := Ghost.upper (rotor L hh.le) 0 (project L x)
    rw [periodic_level,periodic_ordinary,periodic_leg] at ht
    exact ht

theorem field_lower (hh : 0 < h) (x : Site) : magnet h ^ 2 ≤ twoPoint (state h) x :=
  le_of_tendsto_of_tendsto'
    ((Kernel.tendsto_magnetization (N := 2) (i := 0) (by decide) betaChi_pos hh 0).pow 2)
    (two_limit hh x) fun L => FixedCenter.Large.Temperature.sq_level_le_two
      (project L) betaChi_pos.le (a := 1) (by decide) hh _

theorem leg_bounds (hh : 0 < h) (x : Site) :
    harmonic h * magnet h + mixed h x ≤ leg h x ∧
    leg h x ≤ harmonic h * magnet h + 2 * mixed h x := by
  obtain ⟨hr,hp,_⟩ := row_bounds hh x
  unfold leg
  constructor <;> linarith only [hr,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
