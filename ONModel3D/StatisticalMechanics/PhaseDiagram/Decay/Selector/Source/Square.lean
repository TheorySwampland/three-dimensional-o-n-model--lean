module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source.Pair

/-! Finite equally weighted sums of magnetic squares. The clipped
potentials specify the two open ends, and all cross pairings are evaluated
before the lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Mark (Masses Converges)
open Colour (Frame)
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {D b n : ℕ} {h : Threshold.BoundaryState β ν}
  {M : Masses} {A : Filter (ℕ × ℕ)} {α t : ℝ} {Q : Square}

/-- Equal weights on a collection of nodes. -/
def square (b : ℕ) (p : Fin n → Space) (t : ℝ) : Square :=
  ⟨n, fun a y => t * potential b (p a) y, fun a => Source.potential b (p a),
    6 * t ^ 2 * ∑ a, ∑ l, potential b (p a) (p l) ^ 2⟩

def Fair (D b : ℕ) (Q : Square) : Prop :=
  ∃ (n : ℕ) (p : Fin n → Space) (t : ℝ), 0 < t ∧ (∀ a, Node D b (p a)) ∧ Q = square b p t

theorem Fair.potential (hQ : Fair D b Q) :
    (∀ k, Continuous (Q.first k) ∧ Continuous (Q.second k)) ∧
    (∀ k y, 0 < Q.first k y ∧ 0 < Q.second k y) ∧ 0 ≤ Q.norm ∧
      ∃ M : ℝ, ∀ k y, Q.first k y ≤ M ∧ Q.second k y ≤ M := by
  obtain ⟨n, p, t, ht, _, rfl⟩ := hQ
  refine ⟨fun a => ⟨continuous_const.mul (continuous_at_node b (p a)), continuous_at_node b (p a)⟩,
    fun a y => ⟨mul_pos ht (potential_pos _ _ _), potential_pos _ _ _⟩,
    mul_nonneg (by positivity : 0 ≤ 6 * t ^ 2)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _),
    max (t * (side b)⁻¹) (side b)⁻¹, fun a y => ⟨?_, ?_⟩⟩
  · exact le_max_of_le_left (mul_le_mul_of_nonneg_left (potential_bound b (p a) y) ht.le)
  · exact le_max_of_le_right (potential_bound b (p a) y)

theorem Fair.positive [NeBot A] (E : Frame N) (hij : i ≠ j) (hA : A ≤ State.lattice)
    (hm : Converges h i j D A M) (hC : Chain.Colour i j ν)
    (hα : Tendsto (fun r : ℕ × ℕ => Chain.coefficient i j ν r.1) A (𝓝 α))
    (g : ℕ) (hQ : Fair D b Q) (n : ℕ) (c : Fin n → ℝ) (w : Fin n → Word)
    (hw : ∀ k, Apart (w k).place ∧ ∀ v, (w k).place v ∈ half D b g ∧ (w k).charge v ≠ 0) :
    (∑ k, c k * meet α M g Q (w k)) ^ 2 ≤
      Q.norm * ∑ k, ∑ l, c k * c l * mirrored M g (w k) (w l) := by
  obtain ⟨m, p, t, ht, hp, rfl⟩ := hQ
  exact Colour.positive E hij hA hm hC hα c (w := w) hw ht.le
    (f := fun u => place b true (turn (p u))) (f' := fun u => place b false (turn (p u)))
    (F := fun u => Source.potential b (p u)) (F' := fun u => Source.potential b (p u))
    (fun l u => matches_node (hp u) (fun v => ((hw l).2 v).1))
    (k := fun u => place b true (p u)) (k' := fun u => place b false (p u))
    (v := fun u l => Source.potential b (p u) (p l)) (fun u l => paired (hp u) (hp l))
    (fun u => place_turn b true (p u)) (fun u => place_turn b false (p u))
    (fun u => (hp u).right _) (fun u => (hp u).right _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source
end
