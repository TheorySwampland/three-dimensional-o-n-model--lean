module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Stationary


/-! On a plain word all price exponents vanish. Its sampled table is exactly the physical moment at the requested jet order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

open Critical Network Network.Flow Module MvPowerSeries
open Flow.Slot (Room Mass point price)
open Flow.Mark (Book Space gram)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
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


open Initial.Place (Valid)

variable {h : Room F q η γ} (S : Link.Sheet hn ψ h o y)
    (hform : S.form = W.read M ((realForm n).val.comp ψ))

include hform in
theorem ordinary {O : Family} (hv : Valid F O) (hp : Plain O) :
    Full.printed ψ η o y O = Germ.specialize ψ (Mark.moment W.form O) := by
  have ht := S.book.state_eq S.form S.dual S.printed hv.1 hv.2
  have he : count O.2 = 0 := Finset.sum_eq_zero fun i _ => hp i
  rw [he,pow_zero,one_smul,S.book.plain S.form S.dual h.fit hv.1 hp,hform] at ht
  exact ht.trans ((W.aligned M ((realForm n).val.comp ψ)).moment O).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end
