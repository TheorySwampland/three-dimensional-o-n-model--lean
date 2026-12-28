module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Rank

/-! Full rank of the two Ward tests on the specified XY stress tensor.
The positivity and covariance assumptions are supplied by the given conformal
scaling limit. No additional three-point or velocity hypothesis is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Filter QFTInfra.CFT
open scoped Topology

variable {μ : FieldLaw 2} {T : Insertion} {G : ScalarStressKernel 2 (Fin 2)}
    {Δ B : ℝ} {K : Critical.Interaction.Kernel 2} {c w : Part → ℕ → ℝ}

theorem detects_reading (ht : IsConformalStressTensor μ K Δ B G T)
    (hm : UnitCovariance μ Δ) (hΔ : 0 < Δ) : Detects (reading T) := by
  obtain ⟨u, _, hu⟩ := translation_detector ht.insertion ht.ward hm hΔ
  exact ⟨exists_curl_reading ht.conformal ht.threePoint hΔ ht.insertion ht.ward, u, hu.ne'⟩

/-- Once the lattice and reference Ward responses agree along joint
convergent subsequences, both normalized products converge to one. -/
theorem tendsto_of_clusterWard (ht : IsConformalStressTensor μ K Δ B G T)
    (hm : UnitCovariance μ Δ) (hΔ : 0 < Δ)
    (hb : ∀ p, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |c p n * w p n| ≤ C)
    (hc : ClusterWard (reading T) c w) (p : Part) :
    Tendsto (fun n => c p n * w p n) atTop (𝓝 1) :=
  (detects_reading ht hm hΔ).tendsto hb hc p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
