module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Reflection.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Reflection.Test

/-! Transport the period mark in the observed frame, then use symmetry of
the measured table at the original radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Filter Module Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open scoped Topology

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {n M : ℕ} {F : ι → MvPowerSeries ι ℝ}
    {T : Observation ι α} {G : Table ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}


omit [DecidableEq ι] in
theorem Marked.compare {D : Operator ι n} {K : ι → Column ι n} {τ : ℝ}
    {Y : ℕ → Table ι (Jet ℂ n)} (hd : Infinitesimal D)
    (hs : ∀ s i j, Y s i j = Y s j i) (ht : τ ≠ 0)
    (h : Marked τ (1 + D) K Y) : Compare D K Y := by
  have hn : ((1+D)-1)^(n+1) = 0 := by rw [add_sub_cancel_left,nilpotent hd]
  intro i j L
  refine (h.transfer ht hn j i L).congr fun s => ?_
  rw [LinearMap.add_apply,LinearMap.add_apply,one_apply_eq_self,one_apply_eq_self,
    map_add,LinearMap.add_apply,map_add,add_sub_add_left_eq_sub,symmetric _ (hs s) (D (K j))]

theorem Cotangent.Record.test_of_marked (r : Cotangent.Record T F hz M)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (B : ℕ → Table ι (QuotientRing ι F M)) (hs : ∀ s i j, B s i j = B s j i)
    (ht : ∀ i j, Tendsto (fun s => residue F M hz (B s i j)) atTop (𝓝 (G i j)))
    (ha : ∀ k ≤ M, ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet k,
      ∃ τ : ℝ, τ ≠ 0 ∧ Marked τ (1 + columns (project ψ (Cotangent.feedback T r.value)))
        (project ψ r.mark) (fun s => project ψ (B s))) :
    Nonempty (Test F T hz G M) := by
  refine ⟨⟨Cotangent.pair r.value,r.mark,B,hs,ht,?_⟩⟩
  intro k hk ψ
  obtain ⟨he,hk'⟩ := r.sense ψ hk
  obtain ⟨τ,hτ,hu⟩ := ha k hk ψ
  refine ⟨he,hk',Marked.compare (he.infinitesimal (hk'.initial he hd)) ?_ hτ ?_⟩
  · exact fun s i j => congrArg (fun z => (ψ z).val) (hs s i j)
  rw [Cotangent.measured]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
