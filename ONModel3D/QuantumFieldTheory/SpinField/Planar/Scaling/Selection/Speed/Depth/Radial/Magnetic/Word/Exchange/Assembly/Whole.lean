module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Resources
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Clipped
import Mathlib.Tactic.Positivity

/-! Combine the joint coarse forward identity with both original clipping estimates, charging each exponential error only once. -/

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

include h h' ctx pay hq in
set_option maxHeartbeats 2600000 in
theorem whole (a : Arrangement K g j ρ w w' e)
    (hc : Meet.Mixing.Interior K) (hH : 1 ≤ H) (hB : 1 ≤ b₁) (h₀ : 0 < c)
    (hf : ∀ i, (a.point i).Fare hc Q₀ k r₀ δ₀ (p.error J) ((F₁) (e i)) ((F₀) i)) :
    testNorm k 1 ((Survey.panel K Y mark w).series (Profile.test U s (n+1)) x -
      (Survey.panel K Y' mark w').series (Profile.test U s n) x) ≤
        exp (-(4*(p.decay/16))*j)*(5*base k H b₁)^(w.length+1) := by
  let bounds := pay.late.bounds
  have hd := (Wedge.tolerance_pos k).le
  have hu := Cost.half k
  have hr : r₀ ≤ p.s j := Cost.Rate.decrease p.low_pos k (Nat.le_succ j)
  have hs : r₀ ≤ 1 := bounds.order.trans bounds.unit
  have hl : 0 ≤ r₀ := bounds.small
  have hv (i o) : testNorm k r₀ ((F₀) i o) ≤ 2*H := Lift.clipped hH hd hu hl hr _
  have hy (i o) : testNorm k r₀ ((F₁) i o) ≤ 2*H := Lift.clipped hH hd hu hl le_rfl _
  have hV := a.combine hc h.record ctx.light ctx.transfer hd hu bounds.error
    (bounds.high.trans (p.fit J)) hH h'.inside (F₁) (F₀) hy hv hf
  have hX := (h.observe hq (fun i => (h.record.single i).within)).1
  have hY := (h'.observe hb h'.inside).1
  have hU := Lift.word_forward hb hq h'.consistent ctx.advance h.sites hl hs
    (show 0 ≤ 2*H by positivity) (fun i : Index w => Y (w.get i))
    (fun i => (h.record.single i).within) (fun i => (a.point i).raised.coarse.single.within)
    h.separate (F₀) hv
  have ht : w'.length = w.length := by
    simpa only [Index,Fintype.card_fin] using (Fintype.card_congr e).symm
  conv_rhs at hY => rw [ht]
  rw [show Fintype.card (Index w) = w.length from Fintype.card_fin _] at hU
  exact restore_total pay hH hB h₀ ((Exchange.reduce hl hr _ _).trans hX) hU hY hV

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly
end
