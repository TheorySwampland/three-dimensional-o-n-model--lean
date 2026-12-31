module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Projection

/-! A single finite bound controls each parent neighborhood, and
the support projection has the exact cubic multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas
open scoped Classical

variable {n b : ℕ} {A : ℝ}


def zone (A : ℝ) (x : Cell n) := patch n x.center (A/n)

theorem neighborhood (A : ℝ) :
    ∃ M : ℕ, ∀ n > 0, ∀ x : Cell n, (zone A x).card ≤ M := by
  obtain ⟨M,hM⟩ := Atlas.packing A
  exact ⟨M,fun n hn x => hM n hn x.center⟩

theorem mem_zone {ha : 0 ≤ A} {x y : Cell n} (h : (contact n A ha).clash x y) :
    y ∈ zone A x :=
  mem_filter.mpr ⟨mem_univ _,(dist_comm y.center x.center).le.trans h⟩

theorem children (hb : 0 < b) {C D : ℝ} (hc : (b:ℝ)^3 * C ≤ D) (y : Cell n) :
    ∃ t : Finset (Cell (n*b)), (∀ x, Cell.parent hb x = y → x ∈ t) ∧ t.card * C ≤ D := by
  let t : Finset (Cell (n*b)) := univ.filter fun x => Cell.parent hb x = y
  refine ⟨t,fun x hx => mem_filter.mpr ⟨mem_univ _,hx⟩,?_⟩
  have hs : {x : Cell (n*b) | Cell.parent hb x = y} = ↑t := by ext; simp [t]
  have he := Cell.fiber hb y
  rw [hs,Set.ncard_coe_finset] at he
  rwa [he,Nat.cast_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
