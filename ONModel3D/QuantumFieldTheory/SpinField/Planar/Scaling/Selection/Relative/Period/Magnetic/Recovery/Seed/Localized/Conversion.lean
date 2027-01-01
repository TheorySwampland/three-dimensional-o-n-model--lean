module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit
import Mathlib.Tactic.Linarith

/-! Realize the magnetic factors and the cubic lattice price on the same lower jet. -/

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

open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg (entry)
open Speed.Depth.Radial.Magnetic.Word.Seed (physical mark shifted above remainder)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances)
open MeasureTheory

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype κ] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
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


variable {law : Letter.Pattern (A × Tag.Bits) → Jet ℂ n}
    {σ : Group3 →* Equiv.Perm A} (hs : v.U.letter = bits σ)
    (ht : 0 < entry v.system v.W 0 0)
    (hw : W.seed = physical v hs ht)
    (hl : ∀ t, ((realForm n).val.comp ψ)
      (a.eval M (Letter.Center.Test.words v.estimates s.dynamics.Q t)) = law t)
    {U : Values n (A × Tag.Bits → Mass F q)}
    (hr : Reads hn ψ h (o := o) (y := y) U law)
    (b : Beam h S.probes U (mark v)) {p : ℕ}
    (e : Weights W S b p) (hp : 0 < p) (ha : Δ < α)

open Letter.Packet.Field.Low (Outer)
open Letter.Period.Magnetic.Germ (specialize)
open Selection.Return.Local.Response (lower Moves)
open Selection.Return.Local.Pair (jetRead)

variable {h₀ : Outer v} {z : Level s h₀ 3} (π : Projection z) (w : Neutral s)
    {τ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    (heq : ∀ f, specialize ψ f = Jet.project n (specialize τ f))
    {u : Fin r → Jet ℂ n} (hu : Moves a (M+1) w τ u)
    {V : Values n (Mass F q)} (hv : Recognizes π w W u τ S.probes V)
local notation "Φ" => jetRead a (M+1) (lower a (M+1) τ)
set_option maxHeartbeats 1200000

include heq hn in
theorem converted_eval (f : MvPowerSeries (Fin r) ℝ) :
    ((realForm n).val.comp ψ) (a.eval M f) = Φ (a.eval (M+1) f) :=
  Insertion.along_eval hn heq f

include heq e

theorem converted_price (k i : ℕ) :
    Φ (price a (M+1) W.ratio k)^i =
      ((F.ratio.val^3)^(p*i)) • (((b.factor^p)^i)^k) := by
  rw [price,map_smul,map_pow,← converted_eval (hn := hn) heq,smul_pow,e.power]
  rw [pow_right_comm _ k i,pow_mul _ p i,pow_right_comm F.ratio.val 3 p,e.radix]

theorem converted_factor (t : Sight F q n) :
    b.gain t.j^t.size * Φ (Short.Cubic.factor (M+1) W t.word) =
      (b.amplitude * ((realForm n).val.comp ψ) (W.norm M))^t.size := by
  have ht : Short.units (W.charge (M+1)) t.word =
      W.charge (M+1) (orbitUnit F t.j).val ^ t.size := by
    change (∏ _ : Fin t.size, W.charge (M+1) (orbitUnit F t.j).val) = _
    rw [prod_const,card_univ,Fintype.card_fin]
  have h₁ : Φ (W.norm (M+1)) = ((realForm n).val.comp ψ) (W.norm M) :=
    (converted_eval (hn := hn) heq _).symm
  have h₂ : Φ (W.charge (M+1) (orbitUnit F t.j).val) =
      ((realForm n).val.comp ψ) (W.charge M (orbitUnit F t.j).val) :=
    (converted_eval (hn := hn) heq _).symm
  rw [Short.Cubic.factor,ht,map_mul,map_pow,map_pow,h₁,h₂]
  rw [show t.word.1 = t.size from rfl,mul_comm (_ ^ t.size) (_ ^ t.size),
    ← mul_assoc,← mul_pow,e.gain,mul_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
