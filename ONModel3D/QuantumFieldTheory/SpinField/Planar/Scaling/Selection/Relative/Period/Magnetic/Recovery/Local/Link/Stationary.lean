module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Real

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Ratio


/-! Place the real stationary fields in the radial chamber.
The diagonal unit comes from the same physical two-point ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link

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

include hn in
theorem scales : W.Scales M ((realForm n).val.comp ψ) := by
  intro k c x hx d
  have h := congrArg (Separated.along hn ψ) (W.projected M k c x hx d)
  rw [map_mul,map_pow] at h
  exact h

theorem charge (x : ℝ) :
    Jet.constant ℂ n (((realForm n).val.comp ψ) (W.charge M x)) = ((x^Δ : ℝ) : ℂ) := by
  change Jet.constant ℂ n (ψ (W.charge M x)).val = _
  rw [Letter.Period.constant_project a.experiment.zero,W.charge_at]

variable (h : Room F q η γ) (p : Flow.Slot.Placement F q)
    {b : Book κ} (he : F.ends = b.ends) {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → (MvPowerSeries (Fin r) ℝ))}
    (hd : ∀ z, gram F W.form (D z) = z)
    {Y : Family → (MvPowerSeries (Fin r) ℝ)} (hp : b.Printed W.form D F Y)
    (hy : AnalyticAt ℝ y 0)
    (ht : ∀ i, Germ.sample a.drift M (fun z => y z i) =
      reduce a.drift M (Print.scaled F Y η.val i))

def realize (hs : Mark.Orbit.Invariant b (Jet ℂ n)) (he : F.ends = b.ends) (hd : ∀ z, gram F W.form (D z) = z)
    (hp : b.Printed W.form D F Y) (hy : AnalyticAt ℝ y 0)
    (ht : ∀ i, Germ.sample a.drift M (fun z => y z i) =
      reduce a.drift M (Print.scaled F Y η.val i)) : Sheet hn ψ h o y where
  book := b
  eq := he
  form := W.read M ((realForm n).val.comp ψ)
  dual := Print.change (Germ.specialize ψ).toRingHom D
  inverse := (W.aligned M ((realForm n).val.comp ψ)).dual hd
  similar := W.similarity M ((realForm n).val.comp ψ) (scales W hn ψ)
  keeps := W.keeps M ((realForm n).val.comp ψ)
  stable := hs
  factor := ((realForm n).val.comp ψ) (W.charge M F.ratio.val⁻¹)
  dilates := W.dilation M ((realForm n).val.comp ψ) (scales W hn ψ) _
  rate := 1
  strong := le_rfl
  printed := by
    simp only [inv_one,one_pow,one_smul]
    let g := W.aligned M ((realForm n).val.comp ψ)
    refine Print.from_trace (J := Jet ℂ n) (t := trace hn ψ) h.fit
      (W.similarity M ((realForm n).val.comp ψ) (scales W hn ψ)) (g.printed hp) (W.empty_word M ((realForm n).val.comp ψ)) hy ?_
    intro i
    have hu := congrArg (Separated.along hn ψ) (ht i)
    exact hu.trans (Print.weight (F := F) (J := Jet ℂ n)
      (φ := (Germ.specialize ψ).toRingHom) (X := Y)
      (Y := (Germ.specialize ψ).toRingHom ∘ Y) g.scalar (fun _ _ _ => rfl) η.val i)
  analytic := hy
  placement := p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
