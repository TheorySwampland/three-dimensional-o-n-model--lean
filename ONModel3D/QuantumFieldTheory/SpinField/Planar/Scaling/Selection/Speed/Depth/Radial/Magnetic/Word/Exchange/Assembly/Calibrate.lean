module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Values
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Station
import Mathlib.Tactic.Positivity

/-! The mixed sign and the two measured reference costs calibrate each actual neighboring atom. Its common-ring fare is then independent of every other letter in the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox axis Index)
open Expense (StateSpace Position pointKernel)
open Entry (sample Output)
open Layout (diameter)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j B k : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ρ R : Spacing} {α : ℝ} {a a' : Signal.Mark}
    {w w' : List Signal.Mark}
    {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}

local notation "J" => (j+1)
local notation "S" => box (extentBox m J)
local notation "W" => marks b t j u
local notation "W'" => marks b t J u

variable {e : Index w ≃ Index w'} {Q : Model (StateSpace A m (j+1))} {r δ τ : ℝ}
local notation "Y" => Entry.thin m g j
local notation "Y'" => Entry.thin m g J
local notation "B₀" => Layout.budget m 1
open Wedge (tolerance)
open Exchange.Window (Panel Resources)

variable [Nonempty A] [MeasurableSpace A]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X} {v v' : Letters A}
    {p : Cost.Rate k} {mark : Fin 2 → A → ℝ}
    {H c b₁ σ Z A₀ : ℝ}
    (hb : Baseline U s n) (hq : Baseline U s (n+1))
    (h : Panel K g j mark w U s (n+1) x v p H c b₁)
    (h' : Panel K g (j+1) mark w' U s n x v' p H c b₁)
    (ctx : Resources K p (j+1) hb x)
    (pay : Cost.Account p j σ c b₁ Z H A₀)

local notation "Q₀" => table hb S x
local notation "T" => Survey.sites K Y w
local notation "r₀" => p.s J
local notation "δ₀" => tolerance k
local notation "F₀" => fun i : Index w => Leaf.forecast K Y mark U s (n+1) x (w.get i) k (p.s j) H δ₀
local notation "F₁" => fun i : Index w' => Leaf.forecast K Y' mark U s n x (w'.get i) k r₀ H δ₀

variable {i : Index w} {i' : Index w'}
local notation "a₀" => w.get i
local notation "a₁" => w'.get i'
local notation "v₀" => Leaf.normalizer K Y mark U s (n+1) x a₀
local notation "v₁" => Leaf.normalizer K Y' mark U s n x a₁
local notation "f₀" => Lift.read mark v₀ (Prod.snd (Prod.snd a₀))
local notation "f₁" => Lift.read mark v₁ (Prod.snd (Prod.snd a₁))
local notation "d₁" => diameter ρ a₁

open Recovery.Layer.Band.Tree (combine)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg)
open Survey (referenceMass thickness)
variable {ν : State} {L : ℕ} {C₀ H₀ M₀ ξ : ℝ}
local notation "c₀" => referenceMass (K := K) (g := g) (H := thickness 4 j) mark w v i
local notation "c₁" => referenceMass (K := K) (g := g) (H := thickness 4 J) mark w' v' i'
local notation "u₀" => Profile.base (Profile.test U s (n+1) (Leaf.pair K Y mark a₀))
local notation "u₁" => Profile.base (Profile.test U s n (Leaf.pair K Y' mark a₁))

open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
variable {β : Group3 →* Equiv.Perm A} {price : Expense.Price ν m p.high}

include h h' ctx hq pay in
set_option maxHeartbeats 3000000 in
theorem calibrated (z : Alignment K g j ρ a₀ a₁)
    (hc : Meet.Mixing.Interior K) (hK : Respects β K) (hm : Expense.Marked β mark)
    (hs : ∀ g : Group3, g.1 = 1 → Expense.Invariant Q₀ k (Expense.action β S g))
    (hZ : 1 ≤ Z) (hz : ∀ i z, |mark i z| ≤ Z)
    (hv : Cost.Value p J Z u₀ c₀ v₀) (hv' : Cost.Value p J Z u₁ c₁ v₁)
    (hsign : Sign K Q₀ mark (a₀).2.1 v₁ v₀)
    (hp : Wedge.Projection price hc β J k L (p.r J) p.power Z (Real.log (width m)/2) σ Q₀)
    (hf : Projection.Factor ν pay.late.bounds L d₁ J p.high Z p.power A₀ v₀)
    (hf' : Projection.Factor ν pay.late.bounds L d₁ J p.high Z p.power A₀ v₁) :
    Calibrated z hc Q₀ p f₁ f₀ := by
  let y : Relay.Location m J d₁ a₀ a₁ :=
    ⟨z.raised.place,z.close,z.offset,h'.record.upper i',z.space⟩
  have h₀ : (0:Site) ∈ T := Survey.included K Y w i (by simp [Survey.support])
  have h₁ : axis (a₀).2.1 ∈ T := Survey.included K Y w i (by simp [Survey.support])
  have hr := Relay.station (q := pay.late.bounds) (w := price) («Y» := Y) («Y'» := Y')
    hb hq y hc h'.consistent h.consistent hK hm hs ctx.advance h.sites h₀ h₁ ctx.shift
    hZ hz (exp_pos _).le pay.shift pay.precise hv.positive hv'.positive hsign hf hf'
    hp z.large pay.paid ctx.stable ctx.light (a₀).2.2
  change Calibrated z hc Q₀ p (Lift.read mark v₁ (a₁).2.2) f₀
  rw [← z.same]
  exact hr

include h h' ctx hq pay in
set_option maxHeartbeats 3000000 in
theorem measured_fare (z : Alignment K g j ρ a₀ a₁)
    (hc : Meet.Mixing.Interior K) (hK : Respects β K) (hm : Expense.Marked β mark)
    (hs : ∀ g : Group3, g.1 = 1 → Expense.Invariant Q₀ k (Expense.action β S g))
    (ha : Growth ν ξ C₀) (hM : 0 ≤ M₀) (hL : 1 ≤ L)
    (hZ : 1 ≤ Z) (hz : ∀ i z, |mark i z| ≤ Z) (hH : 1 ≤ H) (h₀ : 0 < c)
    (hr : 0 < H₀) (hrel : Cost.Relative ν H₀)
    (hcap : Expense.exponent C₀ M₀ (2*Z) m ≤ p.cap)
    (hpr : A₀ = Cost.ratio C₀ H₀ M₀ ρ)
    (hp : leg ν ((a₀).2.1 * width (combine m L)) ≤ M₀*√c₀*leg ν (combine m L))
    (hp' : leg ν ((a₁).2.1 * width L) ≤ M₀*√c₁*leg ν L)
    (hsign : ∀ {u v₂ : Direction}, coeff 0 u = (√c₀)⁻¹ → coeff 0 v₂ = (√c₁)⁻¹ →
      Sign K Q₀ mark (a₀).2.1 v₂ u)
    (hpj : Wedge.Projection price hc β J k L (p.r J) p.power Z (Real.log (width m)/2) σ Q₀) :
    z.Fare hc Q₀ k r₀ δ₀ (p.error J) ((F₁) i') ((F₀) i) := by
  obtain ⟨hv,hv',hf,hf'⟩ := values h h' pay z ha hM hL hZ hr hrel hcap hpr hp hp'
  have hr' := calibrated (price := price) hb hq h h' ctx pay z hc hK hm hs hZ hz hv hv'
    (hsign hv.start hv'.start) hpj hf hf'
  let hd := pay.late.bounds
  exact fare hb hq h h' ctx pay z hc hH h₀
    (fun y => (Exchange.reduce hd.small hd.order _ _).trans
      (read_bound hv' (zero_le_one.trans hZ) hz _ y))
    (fun y => (Exchange.reduce hd.small hd.order _ _).trans
      (read_bound hv (zero_le_one.trans hZ) hz _ y)) hr'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly
end
