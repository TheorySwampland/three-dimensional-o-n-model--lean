module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Location


/-! Recover the cubic weight at every concentric placement, for all remote words including marked ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M

open Letter.Packet.Field.Low (Outer)
open Letter.Period.Magnetic.Short.Free (Fields)
open Magnetic.Germ (sample specialize)
open Network.Flow (Family Wide)
open Network.Flow.Mark.Book (Remote)
open Network.Flow.Slot (Mass Room)
open scoped Matrix

variable {a M} {n : ℕ} {he : Outer v} {z : Selection.Return.Local.Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} (U : Fields a α) (hn : n ≤ M)
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    (heq : ∀ f, specialize φ f = Jet.project n (specialize ψ f))
    (u : Fin r → Jet ℂ n) {κ : Type} {F : Network.Flow.Frame κ} {η : Wide} {q : ℝ}

open Placement (Layout)
open Seed.Localized
open QFTInfra.Foundation (Point)

def Resolves (P : Probes n F q) (η : Wide) (hA : 1 ≤ F.protect)
    (hq : q < 1/2) (V : Values n (Mass F q)) : Prop :=
  ∀ L : Layout F q q 1, L.center 0 = 0 → ∀ O : Family, Remote F O →
    pair (P O) (fun i => L.product η hA hq (fun _ => V i)) =
      (L.scale 0).val^3 • pair (P O) V

variable [Fintype κ] {γ : ℝ} {h : Room F q η γ} {o : F.Tables}
    {y : (Fin r → ℝ) → Network.Table.Map F.Tone}
    {p w U u} (S : Sheet hn φ h o y)
    (hform : S.form = U.read M ((UniqueCFT.Rigidity.Arc.realForm n).val.comp φ))
    (hu : Response.Moves a (M+1) w ψ u)
    (hl : Axis.Mixed.Laws p w U.spectrum U.seed U.ratio (Response.lower a (M+1) ψ))
    {V : Values n (Mass F q)} (hV : Seed.Recognizes p w U u ψ S.probes V)

include hform hu hl hV in
theorem resolution : Resolves S.probes η h.fit.one h.upper V := by
  intro L hc
  have hs (O : Family) : pair (S.probes O) ((L.scale 0).val^3 • V) =
      (L.scale 0).val^3 • pair (S.probes O) V := by
    refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun l => ?_)
    rw [map_sub,map_smul,← probe_apply,map_smul,probe_apply,sub_self]
  simp_rw [← hs]
  refine relay_eq U hn φ S hform (fun k x c j hj => ?_)
  let O := exteriorWord x c (orbitUnit F j)
  have hO := hj.remote h S.placement c
  have ho : Network.Flow.Mark.Exterior O := by
    have ha := Fin.cons_injective_iff.mp hj.origin
    exact ⟨exteriorWord_plain _ _ _,ha.2,fun i hi => ha.1 ⟨i,hi⟩⟩
  have hg : QFTInfra.Foundation.radius (L.center 0) + (L.scale 0).val ≤ 1 := by
    rw [hc,show QFTInfra.Foundation.radius (0:Point 2) = 0 by simp [QFTInfra.Foundation.radius],
      zero_add]
    exact L.small _
  have h₁ := Full.chart hn φ h.fit.one h.upper η o S.analytic
  rw [Seed.location hV h₁ S.invariant h.fit h.upper hu hl L hg ho hO,hc,hs,hV O ho hO]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
