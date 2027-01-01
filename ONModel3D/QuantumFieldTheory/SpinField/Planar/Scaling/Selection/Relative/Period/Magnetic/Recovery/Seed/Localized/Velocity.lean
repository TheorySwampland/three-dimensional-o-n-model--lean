module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Conversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit
import Mathlib.Tactic.Linarith

/-! The measured central column has the mixed kernel as its observation. Even magnetic multiplicity removes the common unit; odd multiplicity gives zero. -/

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

def columnValue (τ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → J) (t : Sight F q n) :=
  ∑ i, u i * jetRead a (M+1) (lower a (M+1) τ) (Smooth.kernel a (M+1)
    (Fin.cons (Smooth.neutral π w i) (label W.spectrum W.seed ∘ t.c)) (region (origin t.x)))

include heq e hv in
theorem read_column (ha : (b.amplitude * ((realForm n).val.comp ψ) (W.norm M))^2 = 1)
    (t : Sight F q n) :
    t.observer b V = t.dual (columnValue W π w τ u t) := by
  have hh := hv t.word (t.plan.spread.exterior t.c) (t.remote (r := h) b.placement)
  rw [t.observe]
  change t.dual (b.gain t.j^t.size * pair (S.probes t.word) V) = _
  rw [hh,Insertion.density,Function.comp_apply,Insertion.source_read]
  change t.dual (b.gain t.j^t.size *
    (Φ (Short.Cubic.factor (M+1) W t.word) * columnValue W π w τ u t)) = _
  rw [← mul_assoc,converted_factor W S b e heq]
  rcases Nat.even_or_odd t.size with ht|ht
  · have hz : (b.amplitude * ((realForm n).val.comp ψ) (W.norm M))^t.size = 1 := by
      obtain ⟨i,hi⟩ := ht
      rw [hi,← two_mul,pow_mul,ha,one_pow]
    rw [hz,one_mul]
  have hz : columnValue W π w τ u t = 0 := by
    unfold columnValue
    refine sum_eq_zero fun i _ => ?_
    rw [Insertion.odd_kernel π w W (W.prepared.lower.trans W.prepared.upper)
      t.c ht t.plan.spread.origin i,map_zero,mul_zero]
  rw [hz,mul_zero]

omit [Fintype κ] in
include hw hl heq hu hn in
theorem marked_limit (ha : Δ < α)
    {N : ℕ} {G : Fin r → (↥(box N) → A × Tag.Bits) → MvPowerSeries (Fin r) ℝ}
    (hg : Seeded a (M+1) w W.spectrum N G)
    (t : Sight F q n) :
    Tendsto (fun d => t.dual (Φ (price a (M+1) W.ratio t.size)^d *
      cylinder t (mark v) (insertAt law (combine a (M+1) τ u G) 0) m d))
      atTop (𝓝 (t.dual (columnValue W π w τ u t))) := by
  have hg' (x) : Φ (a.eval (M+1) (Letter.Center.Test.words v.estimates s.dynamics.Q x)) =
      law x := (converted_eval (hn := hn) heq _).symm.trans (hl x)
  have hpr := W.prepared
  rw [hw] at hpr
  unfold columnValue
  rw [hw]
  exact marked w π hg' hs ht hpr hu ha hg t.plan.spread.origin t.c t.dual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
