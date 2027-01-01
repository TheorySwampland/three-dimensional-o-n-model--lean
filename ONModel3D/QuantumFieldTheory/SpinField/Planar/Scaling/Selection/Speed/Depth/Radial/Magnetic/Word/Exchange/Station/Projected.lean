module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Construct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Link
import Mathlib.Tactic.Positivity

/-! Project one actual parent and any nearby child at a common location. Both signed colors use the same rule and the same spatial ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox axis)
open Expense (StateSpace Position pointKernel)
open Entry (sample Output)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m j d k n n' : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm A} {Q : Model (StateSpace A m j)}
    {mark : Fin 2 → A → ℝ} {r s M B E Z : ℝ} {a b : Direction}
    {p u : Site}
local notation "S" => box (extentBox m j)

open Exchange.Projection (Bounds Link Projected)
variable {q : Bounds k} {x₀ x₁ x₂ : Point K j d}

open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Expense (Marked Colored Input)
open Exchange.Projection (Factor)
variable {ν : State} {L : ℕ} {α σ ε D H : ℝ} {w : Expense.Price ν m ε}

def direct (mark : Fin 2 → A → ℝ) (i : Fin 2) (z : A) := C (mark i z)

def parent (mark : Fin 2 → A → ℝ) (p : Site) (i : Fin 2)
    (z : Output A (0,{p})) :=
  C (mark i (z ⟨p,mem_singleton_self _⟩))

omit [Fintype A] in
theorem parent_color (hm : Marked β mark) (p : Site) (k : ℕ) :
    Colored (Expense.action β {p}) k (parent mark p) :=
  fun g hg i z => hm.source k g hg i (z ⟨p,mem_singleton_self _⟩)

variable [Nonempty A]

set_option maxHeartbeats 1800000 in
theorem site (ha : Wedge.Projection w hc β j k L q.r D Z α σ Q)
    (hK : Respects β K) (hm : Marked β mark)
    (hz : 0 ≤ Z) (hb : ∀ i z, |mark i z| ≤ Z)
    (hd : exp (α*j) ≤ d)
    (h₁ : Factor ν q L d j ε Z D H a)
    (h₂ : Factor ν q L d j ε Z D H b)
    (he : exp (-σ*j)*H^2 ≤ q.E)
    (t : Point K j d) (o : Offset m) (i : Fin 2) :
    Projected q Q (t.sensor hc) t.large (t.field mark a i o) (t.raised mark b i) := by
  have h₃ := t.sits o
  have hp := Input.point hc β (y := t.child o) h₃
  have hv := Input.local_report hc hK t.letter
  have hf : Colored (fun g => β g) k (direct mark) := hm.source k
  have hx (i z) : testNorm k q.r (direct mark i z) ≤ Z := by
    rw [direct,testNorm,radius_C,realNorm_eq]
    exact hb i z
  have hy (i z) : testNorm k q.r (parent mark t.parent i z) ≤ Z :=
    hx i (z ⟨t.parent,mem_singleton_self _⟩)
  have h₄ : (pointKernel A (t.child o)).Uses t.large :=
    (Expense.point_uses A _).mono (Set.singleton_subset_iff.mpr (Position.narrow (t.position.offset h₃)))
  have h₅ : t.row.Uses t.large :=
    t.letter.uses.mono (fun _ h => Position.narrow (t.position.offset h))
  exact Projection.construct (w := w) ha hd hp hv hf (parent_color hm t.parent k) hz hx hy h₄ h₅
    h₁ h₂ he t.position i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station
end
