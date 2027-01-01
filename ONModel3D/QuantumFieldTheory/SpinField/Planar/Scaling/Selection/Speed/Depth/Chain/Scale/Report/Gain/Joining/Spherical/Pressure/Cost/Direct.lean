module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Entry

/-! A lone original graph is always admissible. Its atom formula needs no radius restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Finset Real
open Acceleration.Scalar
open Spherical.Projection (Canvas)
open Spherical.Projection.Carrier
open scoped Classical

variable {X G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {b p c D H : ℝ}

open Reference Translation.Vacuum
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Layer V}
    [Fintype g.X] {u : Canvas g.X} {m : Gauge u G E k b p c D H}
    {O : g.X → Finset g.X} {R C L : ℝ}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F₀ : Gas g.Item}
    {r : Fusion.Registration (blocks F₀) (Translation.Vacuum.next F₀ g.G g.S) h.H h.S J}
    {B e : ℝ} {s : r.Sizing id (Geometry.rate k) (D*(5*R)) B}

namespace Axis
variable (q : Axis g m O) (t : Space.Vacuum.Parameters (g := g) O D R C L)
    (f : Process s E c e) (hc : (H + D) * (5*R) ≤ s.C)

omit [Fintype g.X] in
theorem accepted {i : Finset g.X} (hi : i ∈ g.S) :
    admitted g.G g.S {.inl i} := by
  have hl : ({.inl i} : Finset g.Item).toLeft = {i} := by
    ext j
    simp [mem_toLeft]
  have hr : ({.inl i} : Finset g.Item).toRight = ∅ := by
    ext j
    simp [mem_toRight]
  rw [admitted,hl,hr]
  refine ⟨g.G.mem_families.mpr ⟨singleton_subset_iff.mpr hi,?_⟩,empty_subset _⟩
  intro a ha b hb _
  exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm

theorem direct (x : V) {j : J} (hj : j ∈ r.domain)
    {i : Finset g.X} (hi : i ∈ g.S) (he : r.label j = {.inl i}) :
    (q.label t f hc).run j (q.ι x) = embed E (e • q.value f x j) := by
  have ha : admitted g.G g.S (r.label j) := he.symm ▸ accepted hi
  rw [Space.Label.run,ite_eq_left ha,value,ite_eq_left ha]
  refine Eq.trans ?_ (f.real j hj (fun i => q.image x i.val))
  apply congrArg (f.op j)
  funext a
  obtain ⟨a,ha⟩ := a
  rw [he,mem_singleton] at ha
  subst a
  exact q.ordinary t (by rw [q.live]; exact hi) x

end Axis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
