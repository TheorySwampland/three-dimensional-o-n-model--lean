module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station.Slide
import Mathlib.Tactic.Linarith

/-! A single translation certificate for real tests supplies the parent comparison, every mixed comparison and every diagonal comparison. -/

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

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {i₀ : ℕ} {t : ℤ} {x : X}
    {η : ℝ} {i : Fin 2}
open Lift (Move)
local notation "D" => exp (Layout.budget m 1*(j:ℝ))
variable [Nonempty A]

open Exchange.Projection (Bounds)
open WordJet.Refine (triangle)
variable {q : Bounds k} {x₀ x₁ : Point K j d}

set_option maxHeartbeats 1500000 in
theorem line (hb : Baseline U i₀ t) (hc' : Consistent U i₀ t)
    (hm : Move U i₀ t x S k D η) (h : Distance m d n n')
    (hz : x₀.parent = 0) (h₁ : x₁.parent = axis n)
    (hB : 0 < B) (hf : ∀ y, |mark i y| ≤ B)
    (ha : testNorm k q.r a ≤ M) (ht : testNorm k q.r b ≤ M)
    (hη : 0 ≤ η) (he : cost B η M ≤ q.E/4)
    (hp : testNorm k q.r ((table hb S x).law
      (x₀.raised mark b i*x₁.raised mark b i)-1) ≤ q.E/4)
    (hc : testNorm k q.r ((table hb S x).law
      (x₀.field mark a i (origin m)*x₁.field mark a i (endOffset h))-1) ≤ q.E/2)
    (h₀ : ∀ o, |coeff 0 ((table hb S x).law
      (x₀.field mark a i o*x₁.raised mark b i))-1| ≤ 1/16) :
    Line h (table hb S x) q x₀ x₁ mark a b i := by
  refine ⟨hc,h₀,fun o => ?_,fun u v hv => ?_,fun u v hv o => ?_⟩
  · exact (children hb hc' hm x₀ x₁ hz hB hf ha hη q.pos q.unit o).trans
      (he.trans (by linarith only [q.price]))
  · have hu := parents hb hc' hm x₀ x₁ u v hz (hv.trans (by rw [h₁])) hB hf ht hη q.pos q.unit
    exact (triangle ..).trans ((add_le_add (hu.trans he) hp).trans_eq (by ring))
  exact (mixed hb hc' hm x₀ x₁ u v hz (hv.trans (by rw [h₁])) hB hf ha ht hη q.pos q.unit o).trans
    (he.trans (by linarith only [q.price]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Station
end
