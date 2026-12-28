module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Graph
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor

/-!
# Carrying a field from a subgraph into an ambient volume
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω : Finset Site}

open LayerBridge.Twist (graphWeight)
open FixedCenter.Large.Plane (re_point)

variable {D : Finset Site}

def coord (x : Site) : C(SpinConfiguration 2, ℝ) :=
  ⟨fun σ => (σ x).val 0, by
    simpa only [Function.comp_def, re_point] using
      XY.continuous_re.comp (XY.point.continuous.comp (continuous_apply x))⟩

def tilt (D : Finset Site) (H : Site → ℝ) : C(SpinConfiguration 2, ℝ) :=
  ⟨fun σ => Real.exp (∑ x ∈ D, H x * coord x σ),
    (continuous_finsetSum _ fun x _ => continuous_const.mul (coord x).continuous).rexp⟩

def clip (D : Finset Site) (H : Site → ℝ) (x : Site) := if x ∈ D then H x else 0

theorem tilt_depends (D : Finset Site) (H : Site → ℝ) : DependsOn (tilt D H) (D : Set Site) := by
  intro σ τ he
  exact congrArg Real.exp (Finset.sum_congr rfl fun x hx =>
    congrArg (fun s : Spin 2 => H x * s.val 0) (he x hx))

theorem coord_sample (i : ↥Ω) (z : ↥Ω → Circle) :
    sample Ω (coord i.val) z = XY.re (z i) := by
  obtain ⟨η,rfl⟩ := (XY.points ↥Ω).surjective z
  simp only [sample, Homeomorph.symm_apply_apply, coord, ContinuousMap.coe_mk, fillRegion,
    dite_eq_left i.property]
  exact (re_point (η i)).symm

theorem tilt_sample (h : D ⊆ Ω) (H : Site → ℝ) :
    sample Ω (tilt D H) = Pressure.field (clip D H) := by
  funext z
  change Real.exp (∑ x ∈ D, H x * sample Ω (coord x) z) = _
  unfold Pressure.field
  refine congrArg Real.exp ?_
  calc
    _ = ∑ x ∈ D, clip D H x * sample Ω (coord x) z :=
      Finset.sum_congr rfl fun x hx => by rw [clip, ite_eq_left hx]
    _ = ∑ x ∈ Ω, clip D H x * sample Ω (coord x) z :=
      Finset.sum_subset h fun x _ hx => by rw [clip, ite_eq_right hx, zero_mul]
    _ = _ := by rw [← Finset.sum_coe_sort]; simp only [coord_sample]

theorem m_ratio {W : (↥Ω → Circle) → ℝ} (hw : 0 < ∫ z, W z ∂XY.product ↥Ω)
    (H : Site → ℝ) (i : ↥Ω) :
    m W H i = Twist.average W (fun z => XY.re (z i) * Pressure.field H z) /
      Twist.average W (Pressure.field H) := by
  rw [m, Twist.average, Twist.average, Twist.average, div_div_div_cancel_right₀ hw.ne']
  simp only [weight, Pi.mul_apply, mul_assoc, mul_comm (W _)]

theorem m_induced (β : ℝ) (o : ↥Ω) (h : D ⊆ Ω) (H : Site → ℝ) (i : ↥Ω)
    (hi : i.val ∈ D) :
    m (induced β o D) (clip D H) i =
      (∫ σ, (coord i.val * tilt D H) σ ∂(volumeLaw β D 0 (exterior 0)).toMeasure) /
        ∫ σ, tilt D H σ ∂(volumeLaw β D 0 (exterior 0)).toMeasure := by
  have hz : 0 < ∫ z, induced β o D z ∂XY.product ↥Ω := by
    simpa only [Z, weight_zero, induced] using Z_pos (first o) (last o) (XY.freeCoupling β D Ω) 0
  have ht := tilt_depends D H
  have hs : DependsOn (coord i.val * tilt D H : C(SpinConfiguration 2, ℝ)) (D : Set Site) := by
    intro σ τ he
    simp only [ContinuousMap.mul_apply, ht he]
    exact congrArg (fun s : Spin 2 => s.val 0 * tilt D H τ) (he i.val hi)
  rw [m_ratio hz, ← average_induced β o h (tilt D H).continuous ht,
    ← average_induced β o h (coord i.val * tilt D H).continuous hs, tilt_sample h]
  have he : sample Ω (coord i.val * tilt D H : C(SpinConfiguration 2, ℝ)) =
      fun z => XY.re (z i) * Pressure.field (clip D H) z := by
    funext z
    change sample Ω (coord i.val) z * sample Ω (tilt D H) z = _
    rw [coord_sample, tilt_sample h]
  rw [he]

theorem m_extend (β : ℝ) (o : ↥Ω) (h : D ⊆ Ω) (H : Site → ℝ) (w x : ↥D) :
    m (induced β w D) H x =
      m (induced β o D) (clip D H) ⟨x.val, h x.property⟩ := by
  have he : Pressure.field (Ω := D) H = Pressure.field (clip D H) := by
    funext z
    unfold Pressure.field
    exact congrArg Real.exp (Finset.sum_congr rfl fun i _ => by rw [clip, ite_eq_left i.property])
  rw [m, weight, he, ← show m (induced β w D) (clip D H) x =
      Twist.average (induced β w D * Pressure.field (clip D H)) (fun z => XY.re (z x)) from rfl,
    m_induced β w (Finset.Subset.refl D) H x x.property, m_induced β o h H _ x.property]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose
end
