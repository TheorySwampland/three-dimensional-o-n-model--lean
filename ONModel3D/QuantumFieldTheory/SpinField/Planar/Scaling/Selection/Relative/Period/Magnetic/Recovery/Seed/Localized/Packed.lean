module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit
import Mathlib.Tactic.Linarith

/-! Identify the packed calibration on all exterior tests by one and the same remainder sequence. -/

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

open Slot (scale)
open Cylinder (extent)
open Mark.Book (Remote)

variable {N d : ℕ} {G : Fin r → (↥(box N) → A × Tag.Bits) → MvPowerSeries (Fin r) ℝ}
    (hg : Seeded a (M+1) w W.spectrum N G)
    (hf : (scale F (p*d)).val * (extent (box N) + q) ≤ q)
local notation "I₀" => pack η h.fit.one h.upper U (box N) (p*d) hf (combine a (M+1) τ u G)

include he hw hl hr e hp ha heq hu hv hg

theorem packed_limit (t : Sight F q n) :
    Tendsto (fun i => (F.ratio.val^3)^(p*i) *
      t.sampleAt b m p (d+i) (shrinkJet h (p*i) I₀)) atTop
        (𝓝 (t.observer b ((scale F (p*d)).val^3 • V))) := by
  have h₁ := amplitude_unit W S he hs ht hw hl hr b e hp ha
  rw [map_smul,smul_eq_mul,read_column W S b e π w heq hv h₁]
  have hd : Tendsto (fun i => d+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i d) tendsto_id
  have h₂ := (marked_limit (hn := hn) W hs ht hw hl π w heq hu ha hg t).comp hd
  refine (h₂.const_mul ((scale F (p*d)).val^3)).congr' ?_
  filter_upwards [exact_packed hn ψ h S.analytic S.invariant hr b t (Smooth.base_one v)
    hp e.radix (combine a (M+1) τ u G) d hf] with i hi
  rw [Function.comp_apply]
  refine Eq.trans ?_ (congrArg ((F.ratio.val^3)^(p*i) * ·) hi.symm)
  rw [converted_price W S b e heq,smul_mul_assoc,map_smul,smul_eq_mul]
  rw [← mul_assoc,mul_add p d i,pow_add,← mul_assoc,Slot.scale_val,inv_pow,
    pow_right_comm F.ratio.val 3 (p*d),inv_mul_cancel₀
      (pow_ne_zero _ (pow_ne_zero _ F.ratio.property.ne')),one_mul]

theorem packed {R : ℕ → Values n E →L[ℝ] Values n E} {l : List ℝ} {C β : ℝ}
    (hb : SpectrumBound h S.probes R l C β) :
    ∀ i O, Remote F O →
      pair (S.probes O) (shrinkJet h i I₀ - (scale F (p*d+i)).val^3 • V) =
        pair (S.probes O) (R i I₀) := by
  have h₁ := amplitude_unit W S he hs ht hw hl hr b e hp ha
  exact cubic b hb (Full.chart hn ψ h.fit.one h.upper η o S.analytic) S.invariant d hp
    (observer_total W S he b e h₁) (observer_limit W S he b hp)
    (packed_limit W S he hs ht hw hl hr b e hp ha π w heq hu hv hg hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
