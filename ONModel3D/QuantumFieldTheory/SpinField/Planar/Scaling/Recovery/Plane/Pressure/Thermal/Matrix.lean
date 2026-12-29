module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Network
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Product
import Mathlib.Tactic.Ring

/-! Periodic canonical transfer traces converge to the Haar partition
of the corresponding finite network. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Matrix

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Scaling.Equator.Loop.Time.Light.Slab
open NonGaussian (betaChi)
open scoped Topology

variable {X : Type} [Fintype X] [DecidableEq X]

abbrev Vertex (L : ℕ+) (X : Type) := ZMod L.val × X
abbrev Edge (L : ℕ+) (X : Type) := Vertex L X × Fin 3

/-- Time, and the two transverse directions, are distinct edge labels
even when their endpoints coincide. -/
def network (L : ℕ+) (f g : X → X) : Network (Vertex L X) (Edge L X) where
  start := Prod.fst
  stop e := ![(e.1.1+1,e.1.2),(e.1.1,f e.1.2),(e.1.1,g e.1.2)] e.2

theorem weight_eq_bondWeight (L : ℕ+) (f g : X → X) (u : Vertex L X → Spin 2) :
    (network L f g).weight Finset.univ (XY.points (Vertex L X) u) =
      bondWeight L f g (fun t x => u (t,x)) := by
  classical
  rw [Network.weight_sum, bondWeight]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  change Real.exp (∑ t : ZMod L.val, ∑ x : X,
    (betaChi * XY.re (XY.point (u (t,x)) / XY.point (u (t+1,x))) +
      betaChi * XY.re (XY.point (u (t,x)) / XY.point (u (t,f x))) +
      betaChi * XY.re (XY.point (u (t,x)) / XY.point (u (t,g x))))) = _
  simp only [← XY.inner_eq, Kernel.bond, ← Real.exp_add, ← Real.exp_sum]
  apply congrArg Real.exp
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => by ring

/-- The powered trace is the uniform sum of the mother-network weight
over the canonical angle grid. -/
theorem Z_eq_graph_average (n : ℕ) (L : ℕ+) (f g : X → X) :
    Z n L f g = (Fintype.card (Vertex L X → Angular.Bits n) : ℝ)⁻¹ *
      ∑ u : Vertex L X → Angular.Bits n,
        (network L f g).weight Finset.univ
          (XY.points (Vertex L X) (Angular.canonical n ∘ u)) := by
  let e := Equiv.curry (ZMod L.val) X (Angular.Bits n)
  rw [Z_eq_average,Fintype.card_congr e]
  congr 1
  symm
  exact Fintype.sum_equiv e _ _ fun u =>
    weight_eq_bondWeight L f g (Angular.canonical n ∘ u)

/-- For a fixed period, angular depth goes to the Haar partition of the
original network. -/
theorem Z_tendsto (L : ℕ+) (f g : X → X) :
    Tendsto (fun n => Z n L f g) atTop (𝓝 ((network L f g).partition Finset.univ)) := by
  let V := Vertex L X
  let G := network L f g
  let W (η : V → Spin 2) : ℝ := G.weight Finset.univ (XY.points V η)
  have hc : Continuous W := (G.continuous_weight Finset.univ).comp (XY.points V).continuous
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have ht (η : V → Spin 2) :
      Tendsto (fun n => W (Angular.canonical n ∘ Angular.record n η)) atTop (𝓝 (W η)) :=
    (hc.tendsto η).comp (tendsto_pi_nhds.mpr fun x => Angular.canonical_tendsto (η x))
  have h := Angular.record_limit (T := V)
    (fun n u => W (Angular.canonical n ∘ u)) (f := W) (C := M)
    (fun _ _ => hM _ (Set.mem_univ _)) (.of_forall ht)
  have he := (XY.points_preserving V).integral_comp (XY.points V).measurableEmbedding
    (G.weight Finset.univ)
  change (∫ η, W η ∂spinProduct 2 V) = G.partition Finset.univ at he
  rw [he] at h
  refine h.congr fun n => ?_
  simp only [smul_eq_mul,W,G,V,Z_eq_graph_average]
  congr 1
  · exact congrArg (fun h : Fintype (Vertex L X → Angular.Bits n) =>
      ((@Fintype.card _ h : ℝ)⁻¹)) (Subsingleton.elim _ _)
  · exact congrArg (fun h : Fintype (Vertex L X → Angular.Bits n) =>
      ∑ u ∈ @Finset.univ _ h, G.weight Finset.univ (XY.points V (Angular.canonical n ∘ u)))
      (Subsingleton.elim _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Matrix
end
