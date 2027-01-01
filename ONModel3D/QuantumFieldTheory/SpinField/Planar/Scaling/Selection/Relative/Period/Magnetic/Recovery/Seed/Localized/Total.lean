module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Exteriors
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Determine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit
import Mathlib.Tactic.Linarith

/-! The snapped observations converge on every local vector, and in a nonzero magnetic normalization they distinguish the full quotient by remote measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology


open Network Network.Flow
open Module
open Network.Flow.Mark (Book Space Trace view)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Short (Cloud locations)
open Slot (Mass Room)
open UniqueCFT.Rigidity.Arc (realForm)
open Recovery.Local.Link (Sheet)
open Full (testAt normal_test)
open QFTInfra.Foundation (Point)

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype κ] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α) {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide}
    {n M : ℕ} {hn : n ≤ M} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (Fin r → ℝ) → Table.Map F.Tone}
    {h : Room F q η γ} (S : Sheet hn ψ h o y)
    (he : S.form = W.read M ((realForm n).val.comp ψ))
    {k j l : ℕ} {x : Cloud k} (c : Fin k → Fin 2) {Y : ℕ → Cloud k}
local notation "J" => Jet ℂ n
local notation "E" => Mass F q

open Letter.Period.Magnetic.Short (origin region snap)
open Letter.Period.Magnetic.Short.Spin (label)
open Selection.Return.Local.Smooth (kernel sites)

variable {U : Values n (A → Mass F q)} {g : Fin 2 → A → ℝ}
    (b : Beam h S.probes U g) {p : ℕ}

include he

theorem observer_limit (hp : 0 < p) (t : Sight F q n) (z : Values n E) :
    Tendsto (fun d => t.sampleAt b m p d z) atTop (𝓝 (t.observer b z)) := by
  refine t.converges b (Full.chart hn ψ h.fit.one h.upper η o S.analytic) S.invariant hp z ?_
  exact moving_read W S he t.c t.plan (t.plan.fit m) (t.plan.converges (Smooth.base_one v))
    z (t.adjusted b)

theorem observer_total (e : Weights W S b p)
    (hu : (b.amplitude * ((realForm n).val.comp ψ) (W.norm M))^2 = 1) : Total b := by
  intro v hv
  refine Recovery.Local.Link.relay W hn ψ S he (fun k x c j hx => ?_)
  have h₀ : 0 < q := lt_of_lt_of_le (by norm_num) h.lower
  obtain ⟨l,hl⟩ := (fits F x h₀).exists
  refine ((e.unit hu j).pow k).mul_right_eq_zero.mp ?_
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun L => ?_
  let t : Sight F q n := ⟨k,x,c,j,l,⟨h₀,h.upper,hx,hl⟩,L⟩
  exact (t.observe b v).symm.trans (hv t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
