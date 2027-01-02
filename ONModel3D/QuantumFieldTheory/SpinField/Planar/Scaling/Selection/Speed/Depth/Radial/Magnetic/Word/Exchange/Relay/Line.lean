module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Measured
import Mathlib.Tactic.Positivity

/-! The line of translated mixed probes only uses the observed signs and the two true reference masses. Its intermediate radius is independent of the final observation radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox axis)
open Expense (StateSpace Position pointKernel)
open Entry (sample)
open Exchange.Station (Point Distance centered Offset)
open Exchange.Projection (Bounds Projected)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m j d k : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm A} {Q : Model (StateSpace A m j)}
    {mark : Fin 2 → A → ℝ} {a b : Signal.Mark} {i : Fin 2}
    {q : Bounds k} {u v : Direction}
local notation "S" => box (extentBox m j)

open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
variable [Nonempty A]
    {ν : State} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s L N : ℕ} {n : ℤ} {x : X}
    {α ε η σ Z H D : ℝ} {w : Expense.Price ν m ε}
    {Y Y' : Signal.Mark → ℕ × Finset Site} {T : Finset Site}
    (hb : Baseline U s n) (hq : Baseline U s (n+1))
    (z : Location m j d a b) (hc : Meet.Mixing.Interior K)
local notation "Q₀" => table hb S x
local notation "v₀" => Leaf.normalizer K Y mark U s (n+1) x a
local notation "v₁" => Leaf.normalizer K Y' mark U s n x b
local notation "R₀" => exp (Layout.budget m 1*(j:ℝ))
local notation "β₀" => fun g : Group3 => Expense.action β S g

include hq in
set_option maxHeartbeats 2200000 in
theorem line
    (hv : Consistent U s n) (hv' : Consistent U s (n+1))
    (hK : Respects β K) (hm : Expense.Marked β mark)
    (hs : ∀ g : Group3, g.1 = 1 → Expense.Invariant Q₀ k (Expense.action β S g))
    (ha : Survey.Advances K (U n) (U (n+1)) s x k N η)
    (ht : T ⊆ box N) (h₀ : (0:Site) ∈ T) (h₁ : axis a.2.1 ∈ T)
    (hsh : Lift.Move U s n x S k R₀ η)
    (hZ : 1 ≤ Z) (hz : ∀ i z, |mark i z| ≤ Z)
    (hη : 0 ≤ η) (hcost : Station.cost Z η q.M ≤ q.E/4)
    (hprec : (((k:ℝ)+1)*η)*(q.M*q.M) ≤ q.E/4)
    (hp₀ : 0 < Profile.base (Profile.test U s (n+1) (Leaf.pair K Y mark a)))
    (hp₁ : 0 < Profile.base (Profile.test U s n (Leaf.pair K Y' mark b)))
    (hsign : Assembly.Sign K Q₀ mark a.2.1 v₁ v₀)
    (hf : Projection.Factor ν q L d j ε Z D H v₀)
    (hf' : Projection.Factor ν q L d j ε Z D H v₁) (i : Fin 2) :
    Station.Line z.distance Q₀ q (z.first hc) (z.second hc) mark v₁ v₀ i := by
  have hx : (z.first hc).parent = 0 := rfl
  have hy : (z.second hc).parent = axis a.2.1 := rfl
  have he : (0:Site) ≠ axis a.2.1 := by
    intro hh
    have hd := Magnet.norm_axis a.2.1
    rw [← hh,norm_zero] at hd
    exact (Nat.cast_pos.mpr (z.distance.positive (z.first hc)) : (0:ℝ) < a.2.1).ne hd
  have hv₀ : testNorm k q.r v₀ ≤ q.M :=
    (le_mul_of_one_le_right (apply_nonneg ..) hZ).trans hf.raw
  have hv₁ : testNorm k q.r v₁ ≤ q.M :=
    (le_mul_of_one_le_right (apply_nonneg ..) hZ).trans hf'.raw
  have hb' (y : A) : testNorm k q.r (Lift.read mark v₀ 0 y) ≤ q.M :=
    (Lift.price hz le_rfl (zero_le_one.trans hZ) 0 y).trans ((mul_comm ..).trans_le hf.raw)
  have hi := Station.child_reference (c := a) (c' := b) (Y := Y') hb hv x hm hs
    hp₁ hx hy z.distance i q.r
  have hg := Station.parent_reference (c := a) (Y := Y) hb hq hv hv' hm hK hs
    ha ht q.pos q.unit h₀ h₁ he hp₀ hb' hx hy i
  exact Station.line hb hv hsh z.distance hx hy (zero_lt_one.trans_le hZ) (hz i)
    hv₁ hv₀ hη hcost (hg.trans hprec) (hi.trans_le (div_nonneg q.price zero_le_two)) (hsign.offset hx hy i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay
end
