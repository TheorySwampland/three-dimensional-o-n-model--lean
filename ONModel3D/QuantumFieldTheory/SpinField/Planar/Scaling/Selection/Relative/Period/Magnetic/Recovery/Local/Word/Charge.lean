module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Units


/-! Install the unit-conversion identities on the physical lower sheet. Both uses share the same sampled scaling character. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {A B : ℝ} {w t : Family}

open MeasureTheory Filter
open UniqueCFT.Rigidity.Arc (Jet)
open Magnetic.Insertion (hard halveBy)
open Selection.Return.Local.Response
open Placement (place)
open Critical (Spacing)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}

variable {D : Data n} {d : Jet ℂ n}

structure Charged (F : Network.Flow.Frame κ) (P : Family → Jet ℂ n) (D : Data n) (d : Jet ℂ n) : Prop where
  small : ∃ t : ℝ, Jet.constant ℂ n d = (t:ℂ) ∧ |t| < F.ratio.val^3
  density : ∀ O i k y, d^k * D.density (join O (leg F k i)) y =
    D.density (attach O i F.ends.unit) y
  value : ∀ O i k, Plain O →
    Valid F (attach O i F.ends.unit) → Valid F (join O (leg F k i)) →
    d^k * P (join O (leg F k i)) = P (attach O i F.ends.unit)

theorem leg_zero (F : Network.Flow.Frame κ) (i : Fin 2) :
    leg F 0 i = leaf ((0,F.ends.unit),i) := by
  have he : Flow.Slot.scale F 0 * F.ends.unit = F.ends.unit := by
    apply Subtype.ext
    change (Flow.Slot.scale F 0).val * F.ends.unit.val = _
    rw [Flow.Slot.scale_val,pow_zero,inv_one,one_mul]
  rw [leg,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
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
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Letter.Period.Magnetic.Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Selection.Return.Local.Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Letter.Period.Magnetic.Short (Cloud origin region locations tags)
open Letter.Period.Magnetic.Short.Free (Fields)
open Smooth (kernel neutral)
open Letter.Period.Magnetic.Germ (specialize)
open Network.Flow (Family)
open Network.Flow.Mark (Exterior Interior moment)
open scoped Matrix

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)

open Insertion MeasureTheory
open Critical (Spacing)
open Smooth (positions)
open QFTInfra.Foundation (radius)


open Network.Flow (Family Wide Plain)
open Network.Flow.Slot (Room Mass)
open UniqueCFT.Rigidity.Arc (realForm)
open Initial.Place (Valid)
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 3000

variable {κ : Type} [Fintype κ] {F : Network.Flow.Frame κ} {δ γ : ℝ} {η : Wide}
    {o : F.Tables} {y : (Fin r → ℝ) → Network.Table.Map F.Tone} {h : Room F δ η γ}
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    (heq : ∀ f, specialize φ f = Jet.project n (specialize ψ f)) (hn : n ≤ M)
    (S : Link.Sheet hn φ h o y)
    (hs : S.form = U.read M ((realForm n).val.comp φ))

include heq hs in
theorem charged (hd : Δ < 1) :
    Charged F (Full.printed φ η o y) (actual p w U ψ u) (ratio U ψ F) := by
  refine ⟨ratio_small U ψ F hd,fun O i k y => restore_density p w U ψ u F O i F.ends.unit k y,?_⟩
  intro O i k ho hv hv'
  have hp : Plain (attach O i F.ends.unit) := ho.join (fun _ => rfl)
  have hp' : Plain (Network.Flow.join O (leg F k i)) := ho.join (fun _ => rfl)
  rw [ordinary U hn φ S hs hv' hp',ordinary U hn φ S hs hv hp,heq,heq]
  exact restore_moment U ψ F O i F.ends.unit k
    (Network.Flow.Mark.plain_interior h.fit hv.1 hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end
