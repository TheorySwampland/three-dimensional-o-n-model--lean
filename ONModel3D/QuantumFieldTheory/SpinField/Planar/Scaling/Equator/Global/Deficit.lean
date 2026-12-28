module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Moment
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Reduction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit
import Mathlib.Tactic.Linarith

/-! A charge gap on the realizing mesh forces a non-Gaussian probe
law. The sharp box is tested before transfer to the probe unit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open Critical NonGaussian MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {a : ℕ → Spacing} {P : FieldLaw 2} {ε : ℝ}

/-- One lower bound on the sharp-box gap excludes Gaussianity for this
realization, and gives the strict sign for all nonnegative quartets. -/
theorem strict_of_mesh_gap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hP : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 P))
    (hε : 0 < ε) (hg : ∀ᶠ i in atTop, ε ≤ Charge.gap ν (meshRadius (a i))) :
    HasNonGaussianMarginal P ∧
      ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
        fourthCumulant P e f < 0 := by
  have hK : P ∈ clusterLaws ν S p := ⟨a, ha, hP⟩
  obtain ⟨hn, hv⟩ := cluster_unit hν hS hp hK
  let hm := Mesh.input_of_free hν
  let z := varianceUnit ν hm.positive.twoPoint_nonneg
  have hF := Mesh.normalized_of_lattice (lattice_scaled hS z)
  obtain ⟨k, Q, M, W, hk, hfine, hj, hl⟩ := hm.arbitrary_mesh hF a ha
  have hQ : ¬ DiagonalWick Q := by
    intro hw
    have ht := Ratio.tendsto_fourthCumulant hl.convergence
      (EuclideanSpace.single (0 : Fin 2) 1) (fun _ => plateau)
    rw [hw plateau plateau_nonneg] at ht
    obtain ⟨j, hj', hgap⟩ := ((ht.eventually_const_lt
      (show -(3 * ε / 4) < 0 by linarith only [hε])).and (hk.tendsto_atTop.eventually hg)).exists
    rw [Charge.gap_eq hν] at hgap
    have hratio := Mesh.boxRatio_le hν (meshRadius_pos (a (k j)))
    have hplat := Mesh.boxDeficit_le_plateau hν hF (hfine j) rfl
    simp only [Function.comp_apply] at hj'
    linarith only [hj', hgap, hratio, hplat]
  have hd := strict_of_not_diagonal hν hF hj hl hQ
  have hne : Q.toMeasure ≠ Measure.dirac (0 : Field 2) := by
    intro he
    have hpos := hl.nondegenerate.2 0 p hp
    rw [he, integral_dirac] at hpos
    simp at hpos
  have hmul := (multiple_on_mesh hS (probe_pos hν hS hp)
    (ha.subseq hk) (w := z) hl.convergence.1 hne (hP.comp hk.tendsto_atTop) hv).symm
  have hs (e : SpinSpace 2) (he : ‖e‖ = 1) (f : Fin 4 → RealTest) (hf : IsQuartet f) :
      fourthCumulant P e f < 0 := by
    obtain ⟨c, hc⟩ := hmul
    rw [hc, fourthCumulant_map_smul]
    exact mul_neg_of_pos_of_neg (pow_pos c.property 4) (hd e he f hf).2.1
  exact ⟨marginal_of_fourth_ne hn (hs (EuclideanSpace.single (0 : Fin 2) 1)
    ((PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one) (fun _ => plateau)
    (fun _ => ⟨plateau_ne_zero, plateau_nonneg⟩)).ne, hs⟩

/-- An all-scale power comparison of the second harmonic suffices
before any stationarity or potential argument. -/
theorem strict_of_charge {C : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hP : P ∈ clusterLaws ν S p)
    (hε : 0 < ε) (hC : 1 ≤ C)
    (hreg : ∀ᶠ R in atTop, Charge.Regular (Charge.mass ν) ε C R) :
    HasNonGaussianMarginal P ∧
      ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
        fourthCumulant P e f < 0 := by
  obtain ⟨c, hc, hg⟩ := Charge.regular_gap hν hε hC (Dipole.fixed_leg_bound hν)
    (Dipole.across_bound hν) (Encounter.encounter_bound hν hε hC)
  obtain ⟨a, ha, hP⟩ := hP
  exact strict_of_mesh_gap hν hS hp ha hP hc ((meshRadius_tendsto ha).eventually (hreg.mp hg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
