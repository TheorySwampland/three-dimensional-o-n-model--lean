module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Projection.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Projection.Axis

/-! Transverse equations from a finite projection whose conjugate
sheets are convergent after a monomial change of parameters. No
descent of the reduced ideal or strong injectivity on the individual
sheets is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection

open MvPowerSeries Selection.Terminal Selection.Branch
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι β γ κ α : Type} [Fintype ι] [Fintype β] [Fintype γ] [Fintype κ]
    {T : Observation ι α} {F : ι → Formal ι}

theorem probe (m : β → γ →₀ ℕ) (h0 : ∀ i, m i ≠ 0) (hi : Function.Injective (exponent m))
    (A : κ → Formal ι →ₐ[ℂ] Formal γ) (u : Formal β →ₐ[ℂ] Formal ι)
    (hl : ∀ k, IsLocalHom (A k)) (hx : ∀ k i, Conv (A k (X i)))
    (hu : IsLocalHom u) (hb : ∀ i, Conv (u (X i)))
    (hc : ∀ k x, A k (u x) = monomialTarget m h0 x)
    (ht : ∀ x, ∃ p, monomialTarget m h0 p = ∑ k, A k x)
    (hk : (⨅ k, RingHom.ker (A k)) = (stationaryIdeal F).radical)
    (hg : Growth T) (hm : MarkerAlong F T.response)
    (hf : ∀ i, constantCoeff (F i) = 0) (hz : ∀ i, T.seed (T.row i) = 0)
    (hr : ∀ z, FiniteReading F (fun a => T.lift a z)) : AnalyticProbe F := by
  obtain ⟨J,_,D,he,hD⟩ := assemble A u (monomialTarget m h0) hl hx hu hb
    (target_local h0) (target_injective h0 hi) (reflects h0 hi) hc ht
  have hd : D.ideal = (stationaryIdeal F).radical := by
    rw [Cover.ideal,he,hk]
  exact hD.probe (by rw [he]; exact hl) hd hg hm hf hz hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection
end
