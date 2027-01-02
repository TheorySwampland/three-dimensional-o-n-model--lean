module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the repeated same-axis calibration to an arbitrary marked site. All reference offsets use the same parent sites and the same three physical rings. -/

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

variable {i : Fin 2}

structure Line (h : Distance m d n n') (Q : Model (StateSpace A m j))
    (q : Bounds k) (x₀ x₁ : Point K j d) (mark : Fin 2 → A → ℝ) (a b : Direction)
    (i : Fin 2) : Prop where
  reference : testNorm k q.r (Q.law (x₀.field mark a i (origin m) *
    x₁.field mark a i (endOffset h))-1) ≤ q.E/2
  positive : ∀ o, |coeff 0 (Q.law (x₀.field mark a i o*x₁.raised mark b i))-1| ≤ 1/16
  diagonal : ∀ o, testNorm k q.r (Q.law (x₀.field mark a i o*x₁.field mark a i o) -
    Q.law (x₀.field mark a i (origin m)*x₁.field mark a i (origin m))) ≤ q.E
  base : ∀ t v : Point K j d, v.parent = t.parent + axis n →
    testNorm k q.r (Q.law (t.raised mark b i*v.raised mark b i)-1) ≤ q.E/2
  shift : ∀ t v : Point K j d, v.parent = t.parent + axis n → ∀ o,
    testNorm k q.r (Q.law (t.field mark a i o*v.raised mark b i) -
      Q.law (x₀.field mark a i o*x₁.raised mark b i)) ≤ q.E/2

variable [Nonempty A] {h : Distance m d n n'}

set_option maxHeartbeats 1900000 in
theorem Line.compare (a₀ : Line h Q q x₀ x₁ mark a b i)
    (hs : StableLaw K (Layout.budget m 1) j k q.r (Wedge.tolerance k) q.τ Q)
    (ht : StableLaw K (Layout.budget m 1) j k q.s (Wedge.tolerance k) q.τ Q)
    (hp : ∀ (t : Point K j d) (o : Offset m),
      Projected q Q (t.sensor hc) t.large (t.field mark a i o) (t.raised mark b i))
    (h₁ : x₁.parent = x₀.parent + axis n) (h₂ : x₂.parent = x₁.parent + axis n)
    (t v : Point K j d) (hv : v.parent = t.parent + axis n) (o : Offset m) :
    ∃ f g, Projection.Pair Q (t.sensor hc) t.large k q.r q.s q.M q.B q.η q.E
       (t.field mark a i o) (t.raised mark b i) f g ∧
      Q.fare (t.sensor hc) k q.s (f-g) ≤ 506*q.B^5*q.E := by
  have hlink (t v : Point K j d) (e : v.parent = t.parent + axis n) :=
    h.link t v e hc hs ht (a₀.base t v e)
  have ha : Projection.AxisData q Q (x₀.sensor hc) (x₁.sensor hc) (x₂.sensor hc)
      x₀.large x₁.large x₂.large (origin m) (endOffset h)
      (x₀.field mark a i) (x₁.field mark a i)
      (x₀.raised mark b i) (x₁.raised mark b i) (x₂.raised mark b i) :=
    ⟨hlink _ _ h₁,hlink _ _ h₂,hp _,hp _,(hp x₂ (origin m)).parent,
      a₀.positive,a₀.shift _ _ h₂,a₀.diagonal,a₀.reference⟩
  obtain ⟨f,g,hfg⟩ := hp t o
  exact ⟨f,g,hfg,ha.align hfg (hp v (origin m)).parent (hlink t v hv) (a₀.shift _ _ hv o)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station
end
