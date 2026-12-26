module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Cluster.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry

/-! A label has a window and a nonnegative weight on each side.
If these constraints hold eventually for each label, replacing the
exceptional values by zero leaves each fixed word eventually unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter
open scoped Topology

variable {I : Type} {ι : Type*} {ν : State} {S : LatticeFamily} {z : UnitFn}
    {μ : FieldLaw 2} {Δ : ℝ}

def Stable.windowTable (μ : FieldLaw 2) (f g : I → RealTest) (r s : I → ℝ) : Stable.Data I :=
  Stable.scaled (fun p n => moment μ (p.map f) (n.map g)) r s

theorem Input.windowTable_pair (h : Input ν S z μ Δ) (f g : I → RealTest) (r s : I → ℝ)
    (x y : I) :
    Stable.windowTable μ f g r s [x] [y] = ((r x * s y * pair μ (f x) (g y) : ℝ) : ℂ) := by
  simp only [Stable.windowTable,Stable.scaled,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,moment_singleton,magnetic_pair h.free h.raw h.limit,Complex.ofReal_mul]

theorem Stable.valid_side {L : Filter ι} (f : ι → I → RealTest) (r : ι → I → ℝ)
    (hf : ∀ x, ∀ᶠ i in L, Window (f i x)) (hr : ∀ x, ∀ᶠ i in L, 0 ≤ r i x) :
    ∃ (g : ι → I → RealTest) (s : ι → I → ℝ), (∀ i x, Window (g i x)) ∧ (∀ i, 0 ≤ s i) ∧
      ∀ p : List I, ∀ᶠ i in L, p.map (g i) = p.map (f i) ∧ p.map (s i) = p.map (r i) := by
  classical
  refine ⟨fun i x => if Window (f i x) then f i x else 0,fun i x => max 0 (r i x),
    ?_,fun _ _ => le_max_left _ _,?_⟩
  · intro i x
    dsimp only
    split
    · assumption
    · exact ⟨HasCompactSupport.zero,fun _ => le_rfl⟩
  · intro p
    have hu : ∀ᶠ i in L, ∀ x ∈ p, Window (f i x) ∧ 0 ≤ r i x :=
      p.finite_toSet.eventually_all.mpr fun x _ => (hf x).and (hr x)
    filter_upwards [hu] with i hi
    exact ⟨List.map_congr_left fun x hx => ite_eq_left (hi x hx).1,
      List.map_congr_left fun x hx => max_eq_right (hi x hx).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
