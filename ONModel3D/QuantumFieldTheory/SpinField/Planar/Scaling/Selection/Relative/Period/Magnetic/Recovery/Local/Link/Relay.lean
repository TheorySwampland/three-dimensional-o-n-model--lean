module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Null
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Retune


/-! Remote high-price tests are determined by separated ordinary clouds. The scalar used to retune the exterior never depends on the inner marked graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link

open Critical Network Network.Flow Module MvPowerSeries
open Flow.Slot (Room Mass point price)
open Flow.Mark (Book Space gram)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Short.Free (Fields)
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype κ] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α) {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide}
    {n M : ℕ} (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    {o : F.Tables} {y : (Fin r → ℝ) → Table.Map F.Tone}

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 3000


open Seed.Localized
open Mark.Book (Remote)
open Letter.Period.Magnetic.Short (locations)

variable {h : Room F q η γ} (S : Sheet hn ψ h o y)
    (he : S.form = W.read M ((realForm n).val.comp ψ))

include he in
theorem relay {v : Values n (Mass F q)}
    (hs : ∀ (k : ℕ) (x : Fin k → Point 2) (c : Fin k → Fin 2) (j : ℕ), Spread F x j →
      pair (S.probes (exteriorWord x c (orbitUnit F j))) v = 0)
    (O : Family) (hO : Remote F O) : pair (S.probes O) v = 0 := by
  have ht : distant S.form ≤ S.vanish v := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨j,hj⟩ := (spreads F (x := locations w) hw.1.2 hw.2).exists
    let c (i : Fin w.1) := (w.2 i).pin.2.2
    have hd := hj.remote h S.placement c
    have hz := S.plain hd (exteriorWord_plain _ _ _) (hs _ _ c _ hj)
    have hr := retune W ((realForm n).val.comp ψ) w (orbitUnit F j)
    rw [← he] at hr
    rw [hr]
    exact Submodule.smul_mem _ _ hz
  obtain ⟨T,hT,hz⟩ := Seed.Localized.socket S.book S.form S.dual h S.placement hO
  let Z : S.Outside := ⟨O,hO,T,hz⟩
  exact (S.vanish_iff v Z).mp (Submodule.smul_mem _ _ (ht hT))

include he in
theorem relay_eq {v w : Values n (Mass F q)}
    (hs : ∀ (k : ℕ) (x : Fin k → Point 2) (c : Fin k → Fin 2) (j : ℕ), Spread F x j →
      pair (S.probes (exteriorWord x c (orbitUnit F j))) v =
      pair (S.probes (exteriorWord x c (orbitUnit F j))) w)
    (O : Family) (hO : Remote F O) : pair (S.probes O) v = pair (S.probes O) w := by
  rw [← sub_eq_zero,← pair_sub]
  exact relay W hn ψ S he (fun k x c j hj => by rw [pair_sub,hs k x c j hj,sub_self]) O hO

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
