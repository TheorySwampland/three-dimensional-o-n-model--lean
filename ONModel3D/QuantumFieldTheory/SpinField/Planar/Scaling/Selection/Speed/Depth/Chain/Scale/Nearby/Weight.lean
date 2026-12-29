module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Table

/-! A bounded record of weighted cylinder probabilities. Every
positive coordinate weight can be canceled when recovering the
corresponding unweighted cylinder limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby

open Filter MeasureTheory Reference BoundedContinuousFunction
open scoped Topology

scoped instance patternTopology (A : Type) : TopologicalSpace (Letter.Pattern A) := ⊥

scoped instance patternDiscrete (A : Type) : DiscreteTopology (Letter.Pattern A) := ⟨rfl⟩

/-- Real bounded functions on the discrete set of finite patterns. -/
abbrev TableSpace (A : Type) := Letter.Pattern A →ᵇ ℝ

variable {A : Type} [MeasurableSpace A]

def table (c : Letter.Pattern A → ℝ) (hc : ∀ x, 0 < c x) (hc' : ∀ x, c x ≤ 1)
    (q : Letters A) : TableSpace A :=
  ofNormedAddCommGroupDiscrete (fun x => c x * Letter.frequency q x) 1 fun x => by
    have hq₀ : 0 ≤ Letter.frequency q x := measureReal_nonneg
    have hq₁ : Letter.frequency q x ≤ 1 := measureReal_le_one
    rw [Real.norm_of_nonneg (mul_nonneg (hc x).le hq₀)]
    exact (mul_le_of_le_one_left hq₀ (hc' x)).trans hq₁

@[simp] theorem table_apply (c : Letter.Pattern A → ℝ) (hc : ∀ x, 0 < c x) (hc' : ∀ x, c x ≤ 1)
    (q : Letters A) (x : Letter.Pattern A) :
    table c hc hc' q x = c x * Letter.frequency q x := rfl

variable (c : Letter.Pattern A → ℝ) (hc : ∀ x, 0 < c x) (hc' : ∀ x, c x ≤ 1)

theorem columns_of_tendsto {ι : Type*} {l : Filter ι} {v : ι → Letters A} {q : Letters A}
    (hz : Tendsto (fun n => table c hc hc' (v n)) l (𝓝 (table c hc hc' q))) :
    ∀ B x, Tendsto (fun n => entries (v n) B x) l (𝓝 (entries q B x)) := by
  intro B x
  let k : Letter.Pattern A := ⟨B,x⟩
  have he : Tendsto (fun n => c k * entries (v n) B x) l (𝓝 (c k * entries q B x)) :=
    ((evalCLM ℝ k).continuous.tendsto _).comp hz
  simpa only [mul_comm (c k),mul_div_cancel_right₀ _ (hc k).ne'] using he.div_const (c k)

theorem columns (v : ℕ → Letters A) (q : Letters A) (σ : ℕ → ℕ) (_hσ : Tendsto σ atTop atTop)
    (hz : Tendsto ((fun n => table c hc hc' (v n)) ∘ σ) atTop (𝓝 (table c hc hc' q))) :
    ∀ B x, Tendsto (fun n => entries (v (σ n)) B x) atTop (𝓝 (entries q B x)) :=
  columns_of_tendsto c hc hc' hz

theorem columns_of_projection {V : Type*} [TopologicalSpace V] {Z : ℕ → V} {o : V}
    (π : V → TableSpace A) (hπ : ContinuousAt π o) (v : ℕ → Letters A) (q : Letters A)
    (hZ : ∀ n, π (Z n) = table c hc hc' (v n)) (ho : π o = table c hc hc' q)
    (σ : ℕ → ℕ) (hz : Tendsto (Z ∘ σ) atTop (𝓝 o)) :
    ∀ B x, Tendsto (fun n => entries (v (σ n)) B x) atTop (𝓝 (entries q B x)) := by
  apply columns_of_tendsto c hc hc'
  have ht : Tendsto (fun n => π (Z (σ n))) atTop (𝓝 (π o)) := hπ.tendsto.comp hz
  simpa only [hZ,ho] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby
end
