module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Energy
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Increase

/-!
# Conditional exponential bounds for an arbitrary table of phase speeds
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics PhaseDiagram
open scoped InnerProductSpace

variable {Λ Ω : Finset Site} {S : Finset LatticeBond} {d : LatticeBond → ℝ} {C : ℝ}

/-- Cost measured with every spin outside the update fixed at angle zero. -/
def Pin (Λ : Finset Site) (S : Finset LatticeBond) (d : LatticeBond → ℝ) (C : ℝ) : Prop :=
  Energy (XY.bondCharge Λ) (fun _ => betaChi) (XY.cut S d Λ) C

theorem update_probe (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ)
    (σ : SpinConfiguration 2) :
    gibbsAverage Λ (probe S d) σ =
      XY.angleAverage (XY.bondCharge Λ) (fun _ => betaChi) (XY.bondPhase Λ σ)
        (slope (XY.bondCharge Λ) (fun _ => betaChi) (XY.cut S d Λ) (XY.bondPhase Λ σ)) := by
  let W := XY.angleWeight (XY.bondCharge Λ) (fun _ => betaChi) (XY.bondPhase Λ σ)
  let F := slope (XY.bondCharge Λ) (fun _ => betaChi) (XY.cut S d Λ) (XY.bondPhase Λ σ)
  have he (G : (↥Λ → Circle) → ℝ) :=
    (XY.points_preserving ↥Λ).integral_comp (XY.points ↥Λ).measurableEmbedding G
  rw [gibbsAverage_finite (continuous_probe S d).measurable, XY.angleAverage, XY.partition,
    ← he W, ← he (fun z => F z * W z)]
  simp only [finiteExpectation, slope_fill hS, XY.weight_eq_angle]
  rfl

theorem update_ratio (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ) (t : ℝ)
    (σ : SpinConfiguration 2) :
    gibbsAverage Λ (ratio S d t) σ =
      XY.partition (XY.bondCharge Λ) (fun _ => betaChi)
        (XY.bondPhase Λ σ * turn (XY.cut S d Λ) t) /
      XY.partition (XY.bondCharge Λ) (fun _ => betaChi) (XY.bondPhase Λ σ) := by
  have he (v : ↥(incidentBonds Λ) → Circle) :=
    (XY.points_preserving ↥Λ).integral_comp (XY.points ↥Λ).measurableEmbedding
      (XY.angleWeight (XY.bondCharge Λ) (fun _ => betaChi) v)
  rw [gibbsAverage_finite (continuous_ratio S d t).measurable, finiteExpectation,
    XY.partition, XY.partition, ← he, ← he]
  simp only [turn_update hS]
  simp only [XY.weight_eq_angle]

theorem Pin.conditional (hc : Pin Λ S d C) (hS : S ⊆ incidentBonds Λ) (t : ℝ)
    (σ : SpinConfiguration 2) :
    Real.exp (t * gibbsAverage Λ (probe S d) σ) ≤
      Real.exp (t^2 * C / 2) * gibbsAverage Λ (ratio S d t) σ := by
  rw [update_probe hS, update_ratio hS, ← mul_div_assoc,
    le_div_iff₀ (XY.partition_pos _ _ _)]
  exact Energy.mgf hc (fun _ => NonGaussian.Threshold.betaChi_pos.le) _ _

theorem free_ratio (hS : S ⊆ incidentBonds Λ) (h : neighborhood Λ ⊆ Ω)
    (d : LatticeBond → ℝ) (t : ℝ) (σ : SpinConfiguration 2) :
    (∫ τ, ratio S d t τ ∂(volumeLaw betaChi Ω 0 σ).toMeasure) ≤ 1 := by
  let A := XY.freeCoupling betaChi Ω Ω
  let q := XY.bondCharge Ω
  let v := turn (XY.cut S d Ω) t
  have hu := hS.trans (incident_mono ((subset_neighborhood Λ).trans h))
  have hi : ∀ e ∈ S, e.1 ∈ Ω ∧ target e ∈ Ω :=
    fun _ he => ⟨h (endpoints_mem (hS he)).1, h (endpoints_mem (hS he)).2⟩
  have hw (η : Pattern 2 Ω) : QFTModel.ONModel3D.weight betaChi Ω 0 η =
      XY.angleWeight q A 1 (XY.points ↥Ω η) := XY.free_weight betaChi (Finset.Subset.refl _) η
  have he (u : ↥(incidentBonds Ω) → Circle) :=
    (XY.points_preserving ↥Ω).integral_comp (XY.points ↥Ω).measurableEmbedding
      (XY.angleWeight q A u)
  have hb := LayerBridge.Twist.partition_le q (XY.freeCoupling_nonneg NonGaussian.Threshold.betaChi_pos.le Ω Ω) v
  have hh := (div_le_one (XY.partition_pos q A 1)).mpr hb
  rw [XY.partition, XY.partition, ← he, ← he] at hh
  let F : C(SpinConfiguration 2,ℝ) := ⟨ratio S d t, continuous_ratio S d t⟩
  change (∫ τ, F τ ∂(volumeLaw betaChi Ω 0 σ).toMeasure) ≤ 1
  rw [integral_volumeLaw, finiteExpectation]
  simp only [F, ContinuousMap.coe_mk, turn_free hu hi]
  simp only [hw]
  exact hh


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
