module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Gap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Plus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading

/-! Transfer the finite ratio estimate to the lattice specification.
A perturbation is allowed on any subset of incident bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {Λ : Finset Site} {S : Finset LatticeBond} {β : ℝ} {d : LatticeBond → ℝ}

def cut (S : Finset LatticeBond) (d : LatticeBond → ℝ) (Λ : Finset Site)
    (e : ↥(incidentBonds Λ)) : ℝ := if e.val ∈ S then d e.val else 0

theorem sum_cut_mul (hS : S ⊆ incidentBonds Λ) (d f : LatticeBond → ℝ) :
    ∑ e, cut S d Λ e * f e.val = ∑ e ∈ S, d e * f e := by
  let g := fun e => (if e ∈ S then d e else 0) * f e
  change ∑ e : ↥(incidentBonds Λ), g e.val = _
  rw [Finset.sum_coe_sort,← Finset.sum_subset hS (f := g) (fun e _ hn => by simp [g,hn])]
  exact Finset.sum_congr rfl fun e he => by simp [g,he]

theorem sum_cut (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ) :
    ∑ e, cut S d Λ e = ∑ e ∈ S, d e := by
  simpa only [mul_one] using sum_cut_mul hS d (fun _ => 1)

theorem readings_update_bond (β : ℝ) (σ : SpinConfiguration 2) (e : ↥(incidentBonds Λ)) :
    readings (updateLaw β Λ σ) (bondValue 2 e.val) =
      angleAverage (bondCharge Λ) (fun _ => β) (bondPhase Λ σ)
        (realTest (bondCharge Λ e) (bondPhase Λ σ e)) := by
  let W := angleWeight (bondCharge Λ) (fun _ => β) (bondPhase Λ σ)
  let F := realTest (bondCharge Λ e) (bondPhase Λ σ e)
  have he (G : (↥Λ → Circle) → ℝ) :=
    (points_preserving ↥Λ).integral_comp (points ↥Λ).measurableEmbedding G
  rw [readings,integral_updateLaw,angleAverage,partition,← he W,← he (fun y => F y * W y)]
  simp only [resample,finiteExpectation,bondValue_apply,bond_inner,weight_eq_angle]
  rfl

theorem gap_bond (β : ℝ) (σ : SpinConfiguration 2) (e : ↥(incidentBonds Λ)) :
    gap (bondCharge Λ) (fun _ => β) (bondPhase Λ σ) e =
      readings (plusLaw β Λ) (bondValue 2 e.val) -
        readings (updateLaw β Λ σ) (bondValue 2 e.val) := by
  rw [plusLaw,readings_update_bond,readings_update_bond,aligned_bondPhase]
  rfl

theorem tiltExponent_fill (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ)
    (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :
    Real.exp (tiltExponent (bondCharge Λ) (cut S d Λ) (bondPhase Λ σ) (points ↥Λ η)) =
      bondTilt 2 S d (fillRegion Λ σ η) := by
  rw [tiltExponent_apply,bondTilt_apply,← sum_cut_mul hS d (fun e => bondValue 2 e (fillRegion Λ σ η))]
  simp only [bondValue_apply,bond_inner]

theorem readings_update_tilt (β : ℝ) (hS : S ⊆ incidentBonds Λ) (d : LatticeBond → ℝ)
    (σ : SpinConfiguration 2) :
    readings (updateLaw β Λ σ) (bondTilt 2 S d) =
      partitionRatio (bondCharge Λ) (fun _ => β) (cut S d Λ) (bondPhase Λ σ) := by
  have he (G : (↥Λ → Circle) → ℝ) :=
    (points_preserving ↥Λ).integral_comp (points ↥Λ).measurableEmbedding G
  rw [readings,integral_updateLaw,partitionRatio,partition,partition,← he,← he]
  simp only [resample,finiteExpectation,angleWeight_decrease,one_mul,tiltExponent_fill hS,
    weight_eq_angle,mul_comm (bondTilt 2 S d _)]

theorem update_tilt_bound (hβ : 0 ≤ β) (hS : S ⊆ incidentBonds Λ)
    (hd : ∀ e ∈ S, d e ∈ Set.Icc 0 β) (σ : SpinConfiguration 2) :
    |readings (updateLaw β Λ σ) (bondTilt 2 S d) - readings (plusLaw β Λ) (bondTilt 2 S d)| ≤
      Real.exp (3 * ∑ e ∈ S, d e) * ∑ e ∈ S, d e *
        (readings (plusLaw β Λ) (bondValue 2 e) -
          readings (updateLaw β Λ σ) (bondValue 2 e)) := by
  have hc (e) : cut S d Λ e ∈ Set.Icc 0 β := by
    unfold cut
    split
    · exact hd _ ‹_›
    · exact ⟨le_rfl,hβ⟩
  have h := ratio_bound (bondCharge Λ) (A := fun _ => β)
    (fun e => (hc e).1) (fun e => (hc e).2) (bondPhase Λ σ)
  rw [sum_cut hS] at h
  simp only [gap_bond] at h
  rw [← sum_cut_mul hS d (fun e => readings (plusLaw β Λ) (bondValue 2 e) -
    readings (updateLaw β Λ σ) (bondValue 2 e)),plusLaw,readings_update_tilt β hS,
    readings_update_tilt β hS,aligned_bondPhase]
  exact h

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
