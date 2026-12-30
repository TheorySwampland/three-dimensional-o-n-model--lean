module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Signed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Neighbour.Two

/-! From the exterior estimate to the moving-temperature strip test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip

open Filter UniqueCFT.Entropy
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (block block_disjoint)
open Light.Plane (rowOn)
open Light.Frequency (displaced order)
open Surface.Plane (step)
open Surface.Plane.Edge (genuine genuine_apply displaced_rows_bound)
open scoped Topology

set_option maxHeartbeats 1100000 in
/-- Uniform estimates for a rectangle and its exterior imply the signed strip test. -/
theorem ExteriorEstimate.strip (h : ExteriorEstimate)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} (b : ℕ → Length.Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)
    (hm : Tendsto (fun i => Real.exp (t i) * Thermal.m (b i)) U (𝓝 0)) :
    StripTest b hW ht := by
  intro Q P hQ hP j σ δ hσ hδ hgap X Y hX hY
  obtain ⟨a,d,hrows⟩ := rectangle_rows hQ hP hσ hδ hgap hX hY
  obtain ⟨A, hA⟩ := X.property
  obtain ⟨D, hD⟩ := Y.property
  let K := max (max A D) 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hXK (p : Index) : ‖X.val p‖ ≤ K :=
    (hA p).trans ((le_max_left A D).trans (le_max_left _ _))
  have hYK (p : Index) : ‖Y.val p‖ ≤ K :=
    (hD p).trans ((le_max_right A D).trans (le_max_left _ _))
  obtain ⟨s, hs, hest⟩ := h a d (δ/2) K (half_pos hδ) hK
  have hsep : ∀ᶠ i in U, ∃ B : Finset Sweep.Site, rowOn W X i B ∧ Light.Edge.rowOutside W Y i B := by
    filter_upwards [hrows] with i hi
    obtain ⟨B, E, hx, hy, hB, hE⟩ := hi
    have hdis : Disjoint E B := Finset.disjoint_left.mpr fun x hxE hxB =>
      ((half_pos hδ).trans_le (hE x hxE _ (hB x hxB))).ne (dist_self _).symm
    refine ⟨B, hx, ?_⟩
    filter_upwards [hy] with q hq
    obtain ⟨hfit, M, hM⟩ := hq
    exact ⟨block q.2 E, block_disjoint q.2 hdis, hfit, M, hM⟩
  let r (i : ℕ) := Real.exp (t i) / 2
  have hr : Tendsto r U atTop := (Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two
  have hm' : Tendsto (fun i => r i * Thermal.m (b i)) U (𝓝 0) := by
    simpa only [r, div_mul_eq_mul_div, zero_div] using hm.div_const 2
  have hn : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ i in U, ∀ odd : Bool,
      ‖displaced (step (b i)) ((genuine b W X).val i) ((genuine b W Y).val i) odd
        (order κ (r i)) (Energy.ticks (r i) s)‖ ≤ K * K * Real.exp (-(order κ (r i) : ℝ)) := by
    filter_upwards [hest] with κ hκ
    obtain ⟨η,hη,hκ⟩ := hκ
    filter_upwards [hrows, hr.eventually hκ, hm'.eventually_lt_const hη] with i hi hiest hm
    obtain ⟨B, E, hx, hy, hB, hE⟩ := hi
    intro odd
    rw [genuine_apply, genuine_apply]
    apply displaced_rows_bound (b i) hW hx hy hXK hYK odd
    intro T S hT hS
    exact hiest (b i) hm B E hB hE T S hT hS odd
  exact ⟨s, hs, tested_of_whole b hW ht hs hsep (vanishes_of_norm_bound b hr hn)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip
end
