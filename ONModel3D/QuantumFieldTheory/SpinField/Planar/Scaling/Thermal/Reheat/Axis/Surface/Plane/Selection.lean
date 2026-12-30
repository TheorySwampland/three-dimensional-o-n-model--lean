module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Discrete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Weak
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Replace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Choose actual matrices whose supports stay in a common
physical box and whose one-step errors tend to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra
open Equator.Plane (block_mono layer)
open Light.Plane (rowOn Framed nested eventually_nested InBox count eventually_count first_step)

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {t : ℕ → ℝ} {P : Light.Patch} {X : Ultra.operators Wave.Layer}

set_option maxHeartbeats 1200000 in
/-- Choose a bounded section of finite readings with a common physical box and
vanishing error after one transfer step on the specified section. -/
theorem select_reading (b : ℕ → Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)
    (hP : Framed (nested U W) t P) (hX : Wave.On (nested U W) P X)
    (ξ : Ultra.sections (family b)) {K : ℝ}
    (hApprox : ∀ i B, rowOn W X i B → ∀ ε : ℝ, 0 < ε →
      ∃ T, Edge.Fixed (b i) B K T ∧
        ‖step (b i) (T (ξ.val i)) - step (b i) (Edge.rowWeak (b i) W i X (ξ.val i))‖ < ε)
    (hK : 0 < K) :
    ∃ T : Ultra.operators (family b), FiniteReading b t T ∧
      Tendsto (fun i => ‖step (b i) (T.val i (ξ.val i)) -
        step (b i) (Edge.rowWeak (b i) W i X (ξ.val i))‖) U (𝓝 0) := by
  classical
  obtain ⟨C, hC, hframe⟩ := hP
  let B (i : ℕ) := layer ⌊C * Real.exp (t i)⌋₊
  have hpos (i : ℕ) : 0 ≤ C * Real.exp (t i) := mul_nonneg hC.le (Real.exp_pos _).le
  have hbox (i : ℕ) : InBox t C i (B i) := by
    intro x hx j
    change x ∈ layer ⌊C * Real.exp (t i)⌋₊ at hx
    rw [layer, Fintype.mem_piFinset] at hx
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hx j)
    have hcoord : |(x j : ℝ)| ≤ (⌊C * Real.exp (t i)⌋₊ : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
    exact hcoord.trans (Nat.floor_le (hpos i))
  let Q : Light.Patch := fun i _ => B i
  have hsub : ∀ᶠ p : Index in nested U W, P.bits p ⊆ Q.bits p := by
    filter_upwards [hframe] with p hp
    apply block_mono le_rfl
    intro x hx
    change x ∈ layer ⌊C * Real.exp (t p.1)⌋₊
    rw [layer, Fintype.mem_piFinset]
    intro j
    apply Finset.mem_Icc.mpr
    rw [Int.natCast_floor_eq_floor (hpos p.1)]
    have hj := abs_le.mp (hp x hx j)
    have hl : -(x j) ≤ ⌊C * Real.exp (t p.1)⌋ :=
      Int.le_floor.mpr (by simpa only [Int.cast_neg] using neg_le.mp hj.1)
    exact ⟨neg_le.mp hl, Int.le_floor.mpr hj.2⟩
  have hfit : ∀ᶠ p : Index in nested U W, Q.bits p ⊆ Light.Patch.total p := by
    apply eventually_nested.mpr
    refine .of_forall fun i => Eventually.filter_mono hW (eventually_curry_iff.mpr ?_)
    filter_upwards [Equator.Plane.Limit.eventually_layer (B i)] with n hn
    exact .of_forall fun _ => block_mono le_rfl hn
  have hrow : ∀ᶠ i in U, rowOn W X i (B i) :=
    eventually_nested.mp (hX.mono hsub hfit)
  let ε (i : ℕ) := Real.exp (-(t i))
  have hchoose (i : ℕ) (hi : rowOn W X i (B i)) :=
    hApprox i (B i) hi (ε i) (Real.exp_pos _)
  let A (i : ℕ) := if hi : rowOn W X i (B i) then (hchoose i hi).choose else 0
  have hfixed (i : ℕ) : Edge.Fixed (b i) (B i) K (A i) := by
    by_cases hi : rowOn W X i (B i)
    · simp only [A, dite_eq_left hi]
      exact (hchoose i hi).choose_spec.1
    · simp only [A, dite_eq_right hi]
      exact Edge.fixed_zero (b i) (B i) hK.le
  let T : Ultra.operators (family b) :=
    ⟨A, ⟨K, fun i => Edge.Fixed.bound (b i) (hfixed i)⟩⟩
  refine ⟨T, ⟨C, K, hC, hK, fun i => ⟨B i, hbox i, hfixed i⟩⟩, ?_⟩
  have hε : Tendsto ε U (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hε
  filter_upwards [hrow] with i hi
  change ‖step (b i) (A i (ξ.val i)) - step (b i) (Edge.rowWeak (b i) W i X (ξ.val i))‖ ≤ ε i
  simp only [A, dite_eq_left hi]
  exact (hchoose i hi).choose_spec.2.le
theorem replace_after_step (b : ℕ → Band) (ht : Tendsto t U atTop)
    {s : ℝ} (hs : 0 < s) (x y : sections (family b))
    (h : Tendsto (fun i => ‖step (b i) (x.val i) - step (b i) (y.val i)‖) U (𝓝 0)) :
    vector U (act (wholePower b (count t s)) x) =
      vector U (act (wholePower b (count t s)) y) := by
  let A := wholePower b (count t s)
  rw [← sub_eq_zero,← map_sub,← norm_eq_zero]
  refine tendsto_nhds_unique (norm_vector U (act A x - act A y)) ?_
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_count ht hs] with i hi
  exact first_step (H := Whole (b i)) (A := step (b i)) (step_norm (b i)) (x.val i) (y.val i) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
