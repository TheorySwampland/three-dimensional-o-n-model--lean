module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! All members of a cluster set use the same positive multiplier.
In particular the limiting covariance and the local comparison are
transported together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom
open scoped Topology

def change (d : Spacing) (μ : FieldLaw 2) : FieldLaw 2 :=
  μ.map (fun ω => d.val • ω)

def cluster (ν : State) (S : LatticeFamily) (p : RealTest) (d : Spacing) : Set (FieldLaw 2) :=
  change d '' clusterLaws ν S p

variable {ν : State} {S : LatticeFamily} {p : RealTest} {d : Spacing}
  {Δ : ℝ} {μ η : FieldLaw 2} {a : ℕ → Spacing}

theorem law_adjust (ν : State) (hS : IsRawField S) (z : UnitFn) (d a : Spacing) :
    law ν S (adjust d z) a = change d (law ν S z a) := by
  rw [law_change ν hS z]
  simp only [adjust, mul_div_cancel_right₀ _ (z a).property.ne', change]

theorem change_limit (hS : IsRawField S) {z : UnitFn}
    (hl : HasFieldLimit atTop (fun j => law ν S z (a j)) μ) (d : Spacing) :
    HasFieldLimit atTop (fun j => law ν S (adjust d z) (a j)) (change d μ) := by
  simp only [law_adjust ν hS z, change]
  exact fieldLimit_map_smul hl (tendsto_const_nhds (x := d.val))

theorem extract (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (d : Spacing) (hv : Vanishing a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw 2), StrictMono k ∧ μ ∈ cluster ν S p d ∧
      HasFieldLimit atTop (fun j => law ν S (adjust d (probeUnit ν S p)) (a (k j))) μ := by
  obtain ⟨k, μ, hk, hl, _⟩ := probe_extract hν hS hp hv
  exact ⟨k, _, hk, ⟨_, ⟨a ∘ k, hv.subseq hk, hl.1⟩, rfl⟩, change_limit hS hl d⟩

theorem realize (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hm : μ ∈ cluster ν S p d) :
    ∃ a : ℕ → Spacing, Vanishing a ∧
      HasFieldLimit atTop (fun j => law ν S (adjust d (probeUnit ν S p)) (a j)) μ := by
  obtain ⟨ρ, hρ, rfl⟩ := hm
  obtain ⟨a, hv, hl⟩ := Heat.cluster_limit hν hS hp hρ
  exact ⟨a, hv, change_limit hS hl d⟩

theorem reconstruct (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hm : μ ∈ cluster ν S p d) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Reconstructs μ M W := by
  obtain ⟨ρ, hρ, rfl⟩ := hm
  obtain ⟨M, W, hr⟩ := Heat.cluster_reconstructs hν hS hp hρ
  exact ⟨_, _, reconstructs_smul hr d⟩

theorem regular_cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hm : μ ∈ cluster ν S p d) : RegularLaw μ := by
  obtain ⟨a, _, hl⟩ := realize hν hS hp hm
  exact RegularLaw.of_limit (fun j => law_regular hν hS _ (a j)) hl

theorem unit_cluster (h : Regular ν (adjust d (probeUnit ν S p)) Δ) (hS : IsRawField S)
    (hp : p ≠ 0) (hg : GridLimit ν (adjust d (probeUnit ν S p)) (powerKernel Δ))
    (hm : μ ∈ cluster ν S p d) : UnitCovariance μ Δ := by
  obtain ⟨_, hv, hl⟩ := realize h.free hS hp hm
  exact covariance_of_mesh h hS hg hv hl

theorem first_cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hm : μ ∈ cluster ν S p d) {A : Source} (ha : Valid A)
    {t : ℝ} (ht : Tendsto (parameter ν S p A) atBot (𝓝 t)) : first μ A = d.val ^ 2 * t := by
  obtain ⟨ρ, hρ, rfl⟩ := hm
  have hc := (continuous_generator (cluster_regular hν hS hp hρ) ha).continuousAt (x := 0)
  rw [change, first_smul hc d.property, first_eq_of_cluster hν hS hp hρ ha ht]

theorem full_of_cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : (cluster ν S p d).Subsingleton) : HasFullLimit ν S := by
  apply (full_iff_subsingleton hν hS hp).mpr
  intro μ hm η hn
  have he : change d μ = change d η := h ⟨_, hm, rfl⟩ ⟨_, hn, rfl⟩
  have undo (ρ : FieldLaw 2) :
      ((change d ρ).map (fun ω => d.val⁻¹ • ω)) = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [change, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable,
      Function.comp_def, inv_smul_smul₀ d.property.ne', Measure.map_id']
  exact (undo μ).symm.trans ((congrArg
    (fun ρ : FieldLaw 2 => ρ.map (fun ω => d.val⁻¹ • ω)) he).trans (undo η))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
end
