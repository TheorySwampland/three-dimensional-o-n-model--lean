module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Board

/-! The two alphabets support arbitrary mixed observations, evaluated with their multiplicities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


open Reference Reference.Tuning Finset Translation.Vacuum
open Projection (Canvas)
open scoped Classical Topology

variable {X V : Type} [Fintype X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {c : Canvas X} {ι : V →L[ℝ] ↥(c.space ℂ G)} {σ : V →L[ℝ] V}

variable {J : Type} {P : J → Type} [∀ j, NormedAddCommGroup (P j)]

namespace Board

variable (b : Board c ι σ P)

omit [Fintype X] [∀ j, NormedAddCommGroup (P j)] in
theorem pair {I K : Type} (u : Finset I) (v : Finset K)
    (x : I → Letter G P) (y : K → Letter G P) :
    read b.joint ((∏ i ∈ u, MvPolynomial.X (x i)) * ∏ j ∈ v, MvPolynomial.X (y j)) =
      b.joint (u.val.map x + v.val.map y) := by
  refine Eq.trans (congrArg (read b.joint) (prod_disjSum u v
    (fun i => MvPolynomial.X (Sum.elim x y i))).symm) ?_
  rw [read_prod]
  exact congrArg b.joint (Multiset.map_disjSum (s := u.val) (t := v.val) (Sum.elim x y))

omit [Fintype X] in
theorem original_recorded (s : Finset (Finset X)) (t : Finset J)
    (x : V) (v : ∀ j, P j) (hv : ∀ j ∈ t, v j ≠ 0) :
    b.layer.read ((∏ i ∈ s, b.layer.graph x i) * ∏ j ∈ t, b.recorded j (v j)) =
      b.joint (s.val.map (b.atom x) + t.val.map (b.encode v)) := by
  refine Eq.trans (congrArg (read b.joint) ?_) (b.pair s t (b.atom x) (b.encode v))
  refine congrArg (fun z => (∏ i ∈ s, MvPolynomial.X (b.atom x i)) * z) ?_
  refine prod_congr rfl fun j hj => ?_
  exact ite_eq_right (hv j hj)

end Board

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
