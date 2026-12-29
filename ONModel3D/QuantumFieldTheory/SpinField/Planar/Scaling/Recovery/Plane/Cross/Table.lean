module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cross.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Table

/-! Recover a joint table of positive and negative magnetic records
under the same conditional projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cross

open Critical Scaling Filter MeasureTheory
open Strong.Mesh (field)
open Block.Union.Extend (pair local_read)
open NonGaussian (betaChi)
open Cell (read Row)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {μ : FieldLaw 2}
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing}

theorem table (r : Realization ρ ν.toMeasure μ π G (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {b c : ℕ → Cut} (hb : Block.Generates future μ b) (hc : Block.Generates past μ c)
    (j : ℕ) (u : Row j × Row j → ℝ) : Test r (u ∘ pair b c j) := by
  classical
  let keep (v w : Row j) : ℝ := if w = v then 1 else 0
  let f (v : Row j) := (keep v ∘ read b j) * ((fun w => u (v,w)) ∘ read c j)
  have he : u ∘ pair b c j = fun ω => ∑ v, f v ω := by
    funext ω
    simp [f,keep,pair,ite_mul]
  rw [he]
  refine Test.sum (X := f) fun v => ?_
  have hx := row r hν hS ha hl hn .forward hb j (keep v)
  have hy := row r hν hS ha hl hn .reverse hc j (fun w => u (v,w))
  refine hx.product hy hν hS ((measurable_of_finite _).comp (local_read hb j))
    ((measurable_of_finite _).comp (local_read hc j)) (markov hν hS ha hl hn) ?_
    (C := ∑ w, ‖u (v,w)‖) ?_
  · intro ω
    simp only [Function.comp_apply,keep]
    split <;> simp
  intro ω
  exact (Real.norm_eq_abs _).symm.trans_le (Strong.Coupling.row_bound (fun w => u (v,w)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cross
end
