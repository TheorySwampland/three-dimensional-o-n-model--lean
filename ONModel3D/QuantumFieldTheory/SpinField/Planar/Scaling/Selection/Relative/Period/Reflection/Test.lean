module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Cotangent.Observation

/-! Use the stationary observation and the measured pairing in the same
finite quotient. The axis step is needed only after scalar projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Filter Module Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open scoped Topology

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {n M : ℕ} {F : ι → MvPowerSeries ι ℝ}
    {T : Observation ι α} {G : Table ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}

theorem Cotangent.Record.test (r : Cotangent.Record T F hz M)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (B : ℕ → Table ι (QuotientRing ι F M)) (hs : ∀ s i j, B s i j = B s j i)
    (ht : ∀ i j, Tendsto (fun s => residue F M hz (B s i j)) atTop (𝓝 (G i j)))
    (ha : ∀ k ≤ M, ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet k,
      ∃ τ : ℝ, τ ≠ 0 ∧ Axis.Along τ (1 + columns (project ψ (Cotangent.feedback T r.value)))
        (fun s => project ψ (B s))) :
    Nonempty (Test F T hz G M) := by
  refine ⟨⟨Cotangent.pair r.value,r.mark,B,hs,ht,?_⟩⟩
  intro k hk ψ
  obtain ⟨he,hk'⟩ := r.sense ψ hk
  obtain ⟨τ,hτ,hu⟩ := ha k hk ψ
  refine ⟨he,hk',compare_of_axis (he.infinitesimal (hk'.initial he hd)) _ ?_ hτ ?_⟩
  · exact fun s i j => congrArg (fun z => (ψ z).val) (hs s i j)
  rw [Cotangent.measured]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
