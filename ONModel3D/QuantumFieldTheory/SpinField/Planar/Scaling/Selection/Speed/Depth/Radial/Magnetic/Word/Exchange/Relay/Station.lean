module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Line
import Mathlib.Tactic.Positivity

/-! Calibrate a displaced child letter against one genuine parent block through an arbitrary separated physical ring. Both signed arms retain their exterior tests. -/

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
set_option maxHeartbeats 3200000 in
theorem station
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
    (hf' : Projection.Factor ν q L d j ε Z D H v₁)
    (hp : Wedge.Projection w hc β j k L q.r D Z α σ Q₀)
    (hd : exp (α*j) ≤ d) (he : exp (-σ*j)*H^2 ≤ q.E)
    (hr : StableLaw K (Layout.budget m 1) j k q.r (Wedge.tolerance k) q.τ Q₀)
    (hr' : StableLaw K (Layout.budget m 1) j k q.s (Wedge.tolerance k) q.τ Q₀) (i : Fin 2) :
    ∃ f g, Projection.Pair Q₀ (z.place.read hc) (Layout.outer m j d b.1 : Set Site)
      k q.r q.s q.M q.B q.η q.E
      (report (pointKernel A ⟨b.1,z.place.point⟩) (Lift.read mark v₁ i))
      (report (sample K (0,{a.1}) (z.actual hc).letter.within)
        (Lift.at_site a.1 (Lift.read mark v₀ i))) f g ∧
      (Q₀).fare (z.place.read hc) k q.s (f-g) ≤ 506*q.B^5*q.E := by
  have hh := line hb hq z hc hv hv' hK hm hs ha ht h₀ h₁ hsh hZ hz hη hcost hprec
    hp₀ hp₁ hsign hf hf' i
  have hx (t : Point K j d) (o : Offset m) :=
    Station.site (w := w) (q := q) hp hK hm (zero_le_one.trans hZ) hz hd hf' hf he t o i
  have hs₁ : (z.second hc).parent = (z.first hc).parent + axis a.2.1 :=
    (zero_add _).symm
  have hs₂ : (z.third hc).parent = (z.second hc).parent + axis a.2.1 := rfl
  let y := z.actual hc
  obtain ⟨f,g,hfg,hfare⟩ := hh.compare hr hr' hx hs₁ hs₂ y (z.forward hc) rfl y.residue
  rw [Station.Point.field,y.at_residue] at hfg
  exact ⟨f,g,hfg,hfare⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay
end
