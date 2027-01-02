module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Resources
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Raised
import Mathlib.Tactic.Positivity

/-! Convert the calibrated, signed outer forecasts into an estimate for the clipped measurements on the two given thin rings. -/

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

def Calibrated (z : Alignment K g j ρ a a') (hc : Meet.Mixing.Interior K)
    (Q : Model (StateSpace A m J)) (p : Cost.Rate k) (u v : A → Direction) :=
  ∃ f g, Projection.Pair Q (z.outer hc) (region m J ρ a')
    k (p.r J) (p.s J) (p.M J) (p.B J) (p.η J) (p.E J)
    (report (pointKernel A ⟨a'.1,z.raised.place.point⟩) u)
    (report (sample K (0,{a.1}) z.raised.letter.within) (Lift.at_site a.1 v)) f g ∧
      Q.fare (z.outer hc) k (p.s J) (f-g) ≤ 506*(p.B J)^5*p.E J

include h h' ctx pay hq in
set_option maxHeartbeats 3000000 in
theorem fare (z : Alignment K g j ρ a₀ a₁) (hc : Meet.Mixing.Interior K)
    (hH : 1 ≤ H) (h₀ : 0 < c)
    (hf : ∀ y, testNorm k r₀ ((f₁) y) ≤ p.M J)
    (hu : ∀ y, testNorm k r₀ ((f₀) y) ≤ p.M J)
    (hp : Calibrated z hc Q₀ p f₁ f₀) :
    z.Fare hc Q₀ k r₀ δ₀ (p.error J) ((F₁) i') ((F₀) i) := by
  obtain ⟨f,v,ha,hv⟩ := hp
  let d := pay.late.bounds
  have hδ := (Wedge.tolerance_pos k).le
  have hd := Cost.half k
  have hr : r₀ ≤ p.s j := Cost.Rate.decrease p.low_pos k (Nat.le_succ j)
  have hf₁ (o) : testNorm k r₀ ((F₁) i' o) ≤ p.M J :=
    (Lift.clipped hH hδ hd d.small le_rfl _).trans pay.limit
  have hf₀ (o) : testNorm k r₀ ((F₀) i o) ≤ p.M J :=
    (Lift.clipped hH hδ hd d.small hr _).trans pay.limit
  have hg₁ := Lift.read_self hb h'.consistent h'.isolated h'.inside i' z.raised.place.point
  have hg₀ := Lift.raised hb hq h'.consistent h.consistent ctx.advance h.isolated h.record
    h.sites d.small hr (d.order.trans d.unit) hH hδ hd pay.limit i
      z.raised.letter.within z.raised.coarse.single.within hu
  have h₁ := z.raised.fine.compare z.raised.place (hc := hc)
    ctx.transfer ctx.light hδ hd d.cost d.lower d.room d.small d.order hf hf₁
    (fun y hy => (hg₁ y hy).trans (pay.child_fee h₀)) ha.fine
  have h₂ := z.raised.coarse.compare z.raised.place (hc := hc)
    ctx.transfer ctx.light hδ hd d.cost d.lower d.room d.small d.order
    (f := Lift.at_site (a₀).1 f₀) (fun y => hu _) hf₀
    (fun y hy => (hg₀ y hy).trans pay.parent_fee) ha.parent
  exact (Projection.fares h₁ h₂ hv).trans pay.fee

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly
end
