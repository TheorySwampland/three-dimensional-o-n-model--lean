module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A common mass limit from local limits and tail bounds

The clipping level is chosen after the error tolerance. It does
not depend on the mesh or the direction word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid

open Critical MeasureTheory QFTInfra.Foundation Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Dose.Forest
open scoped Topology
variable {M n k : ℕ} {X : Config 2 k} {u v : ℕ → ℕ}

private theorem common {f g : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ x : ℝ, ∀ᶠ i in atTop, dist (f i) x < ε ∧ dist (g i) x < ε) :
    ∃ x, Tendsto f atTop (𝓝 x) ∧ Tendsto g atTop (𝓝 x) := by
  have hc : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨x,hx⟩ := h _ (half_pos he)
    obtain ⟨N,hN⟩ := eventually_atTop.1 hx
    refine ⟨N,fun i hi j hj => ?_⟩
    exact (dist_triangle_right _ _ x).trans_lt
      ((add_lt_add (hN i hi).1 (hN j hj).1).trans_eq (add_halves _))
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,hx,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have hp : 0 < ε/3 := by positivity
  obtain ⟨y,hy⟩ := h _ hp
  filter_upwards [hy,Metric.tendsto_nhds.mp hx _ hp] with i hi hi'
  refine (dist_triangle _ (f i) _).trans_lt ?_
  linarith only [hi.1,hi.2,hi',dist_triangle_right (g i) (f i) y]

theorem same (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (htu : Tendsto u atTop atTop) (htv : Tendsto v atTop atTop)
    (A B : ℕ → (Fin n → LatticeBond) → ℝ)
    (ha : ∀ ε > 0, ∃ L > 0, ∀ᶠ i in atTop,
      mass (M+1) (u i) (fun x => max 0 (|A i x|-L)) ≤ ε)
    (hb : ∀ ε > 0, ∃ L > 0, ∀ᶠ i in atTop,
      mass (M+1) (v i) (fun x => max 0 (|B i x|-L)) ≤ ε)
    (hs : ∀ Y : Config 2 n, Function.Injective Y → (∀ i l, Y i ≠ X l) →
      (∀ i, ‖Y i‖ ≠ (M:ℝ)+1) → (∀ i, ‖Y i‖ ≠ (M:ℝ)+2) →
      ∀ j : Fin n → Fin 3, ∃ c : ℝ,
        Tendsto (fun i => A i (bonds hu i j Y)) atTop (𝓝 c) ∧
        Tendsto (fun i => B i (bonds hv i j Y)) atTop (𝓝 c)) :
    ∃ c, Tendsto (fun i => mass (M+1) (u i) (A i)) atTop (𝓝 c) ∧
      Tendsto (fun i => mass (M+1) (v i) (B i)) atTop (𝓝 c) := by
  refine common fun ε he => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨L,hL,h₁⟩ := ha _ hp
  obtain ⟨H,_,h₂⟩ := hb _ hp
  have hl := hL.trans_le (le_max_left L H)
  obtain ⟨c,hc,hc'⟩ := bounded hu hv htu htv hs hl.le
  refine ⟨c,?_⟩
  filter_upwards [h₁,h₂,Metric.tendsto_nhds.mp hc _ hp,Metric.tendsto_nhds.mp hc' _ hp]
    with i h₁' h₂' hi hi'
  have he' : ε/3 + ε/3 < ε := by linarith only [he]
  exact ⟨(dist_triangle _ _ _).trans_lt ((add_le_add
      ((cut_cost hl.le (le_max_left L H) (A i)).trans h₁') hi.le).trans_lt he'),
    (dist_triangle _ _ _).trans_lt ((add_le_add
      ((cut_cost hl.le (le_max_right L H) (B i)).trans h₂') hi'.le).trans_lt he')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid
end
