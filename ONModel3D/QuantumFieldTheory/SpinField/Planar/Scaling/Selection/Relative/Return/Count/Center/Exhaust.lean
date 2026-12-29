module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Center.Contract
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Result

/-! The exterior face error can be made arbitrarily small while
the layer, endpoint positions and diameter step are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial)
open scoped ENNReal Topology

variable {x y : Site} {z : ℤ} {t l A : ℕ} {K ε : ℝ}
    {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

theorem eventually_center_contraction (hν : IsFreeBoundaryState betaChi ν)
    (hA : 2 ≤ A) (hK : 0 < K) (ht : t ≤ l) (hε : 0 < ε)
    (hx : z < x 0) (hy : y 0 ≤ z)
    (hlocal : ∀ c : Site, c 0 = z → ∀ᶠ m in atTop, ∀ a b : ↥(box m), a.val = x → b.val = y →
      sample 1 a b (touch c l ∩ confined z c (A * l)) ≤
        4 * (ENNReal.ofReal (centerBudget A) * sample 1 a b (confined z c (A * l)) +
          ENNReal.ofReal K * sample 1 a b ((tight z t)ᶜ ∩ confined z c (A * l)))) :
    ∀ᶠ m in atTop, ∀ a b : ↥(box m), a.val = x → b.val = y →
      (mass z t a b).toReal ≤ (1 - centerRate A K) * (mass z (2 * (A * l)) a b).toReal + ε := by
  obtain ⟨r, hr⟩ := (eventually_subset_box ({x, y} : Finset Site)).exists
  have hxr : x ∈ box r := hr (by simp)
  have hyr : y ∈ box r := hr (by simp)
  have htail : Tendsto (fun N => 12 * axial ν N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (NonGaussian.Qualification.axial_tendsto_zero hν).const_mul (12 : ℝ)
  obtain ⟨N, hN, hsmall⟩ := ((eventually_ge_atTop (2 * r)).and (htail.eventually_le_const hε)).exists
  have hR : t + l ≤ A * l :=
    (show t + l ≤ 2 * l by omega).trans (Nat.mul_le_mul_right l hA)
  have hbox : Tendsto (box : ℕ → Finset Site) atTop atTop := tendsto_atTop.mpr eventually_subset_box
  have hleft := hbox.eventually (eventually_mass_centers hν hxr hyr hN hR hx hy)
  have hright := (eventually_all_finset (slice (N + l) z)).mpr fun c hc =>
    hlocal c (mem_filter.mp hc).2
  filter_upwards [hleft, hright] with m h₁ h₂ a b hax hby
  refine center_contraction hA hK ht hε.le (hax.symm ▸ hx) (hby.symm ▸ hy)
    (C := slice (N + l) z) (fun c hc => (mem_filter.mp hc).2) ?_
    (fun c hc => h₂ c hc a b hax hby)
  exact (h₁ a b hax hby).trans
    (add_le_add le_rfl (mul_le_mul_right (ENNReal.ofReal_le_ofReal hsmall) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
