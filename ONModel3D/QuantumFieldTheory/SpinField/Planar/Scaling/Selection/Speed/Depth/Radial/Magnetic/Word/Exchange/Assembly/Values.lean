module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Radius
import Mathlib.Tactic.Positivity

/-! Use the common fine observation radius to bound both normalized projections and the signed tests of their original readings. -/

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

omit [Nonempty A] [MeasurableSpace A] [Fintype A] in
theorem read_bound {d e' : ℝ} {f : Direction}
    (v : Cost.Value p J Z d e' f)
    (hZ : 0 ≤ Z) (hm : ∀ i z, |mark i z| ≤ Z) (i₀ : Fin 2) (z : A) :
    testNorm k (p.r J) (Lift.read mark f i₀ z) ≤ p.M J := by
  refine (Lift.price hm (le_refl (testNorm k (p.r J) f)) hZ i₀ z).trans ?_
  exact (mul_comm ..).trans_le v.raw

omit [Nonempty A] in
include h h' pay in
set_option maxHeartbeats 1800000 in
theorem values (z : Alignment K g j ρ a₀ a₁)
    (ha : Growth ν ξ C₀) (hM : 0 ≤ M₀) (hL : 1 ≤ L) (hZ : 1 ≤ Z)
    (hH : 0 < H₀) (hrel : Cost.Relative ν H₀)
    (hcap : Expense.exponent C₀ M₀ (2*Z) m ≤ p.cap)
    (hpr : A₀ = Cost.ratio C₀ H₀ M₀ ρ)
    (hp : leg ν ((a₀).2.1 * width (combine m L)) ≤ M₀*√c₀*leg ν (combine m L))
    (hp' : leg ν ((a₁).2.1 * width L) ≤ M₀*√c₁*leg ν L) :
    Cost.Value p J Z u₀ c₀ v₀ ∧ Cost.Value p J Z u₁ c₁ v₁ ∧
    Projection.Factor ν pay.late.bounds L d₁ J p.high Z p.power A₀ v₀ ∧
    Projection.Factor ν pay.late.bounds L d₁ J p.high Z p.power A₀ v₁ := by
  have hd := z.positive
  have hr := Cost.ratio_upper (ρ := ρ) (a := a₁) hd
  have hv := Cost.value ha hM hZ (hL.trans (Nat.le_add_left ..)) hcap
    (Nat.le_succ j) h.record h.consistent h.exact hp (h.norm i)
  have hv' := Cost.value ha hM hZ hL hcap (le_refl J)
    h'.record h'.consistent h'.exact hp' (h'.norm i')
  refine ⟨hv,hv',pay.factor hv ?_,pay.factor hv' ?_⟩
  · rw [hpr]
    exact Cost.parent ha hH hrel hM hL hd z.offset (h.record.distance i)
      hr hp (apply_nonneg ..) hv.size
  rw [hpr]
  exact Cost.child ha hH hrel hM hL hd z.offset.wide hr hp' (apply_nonneg ..) hv'.size

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly
end
