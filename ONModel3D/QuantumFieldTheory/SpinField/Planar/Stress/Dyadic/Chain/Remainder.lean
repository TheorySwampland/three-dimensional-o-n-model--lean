module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Scale

/-!
# Uniform Taylor remainder at every set of labels

For a velocity term of degree `k + 1` the coefficient with `j` position
derivatives gains precisely `k + j` powers of the localization radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

variable {J : Jet} {I : Flux} {o x y z : Point 2} {r B D : ℝ} {k : ℕ}

theorem centroid_site (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) (hz : ‖z - o‖ ≤ r) :
    ‖centroid x y z - o‖ ≤ r := by
  have he : centroid x y z - o = (1 / 3 : ℝ) • ((x - o) + (y - o) + (z - o)) := by
    unfold centroid
    module
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  linarith [norm_add_le (x - o) (y - o), norm_add_le (x - o + (y - o)) (z - o)]

theorem Gauge.flux_bound {X : Motion} (h : Gauge o r D X)
    (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) (hz : ‖z - o‖ ≤ r) :
    |rigidFlux X x y z| ≤ 36 * D * r ^ 3 := by
  have hr := (norm_nonneg _).trans hx
  have hD := h.nonneg
  rw [rigidFlux, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  refine (triple_bound _ _ _).trans ?_
  calc
    _ ≤ 6 * (3 * D * r) * (2 * r) * (2 * r) := by
      gcongr
      · exact h.at_site (centroid_site hx hy hz)
      · exact dist_bound hy hx
      · exact dist_bound hz hx
    _ = _ := by ring

namespace LocalBound

theorem gauge (h : LocalBound J I o r B k) (hx : ‖x - o‖ ≤ r) :
    Gauge o r (B * r ^ k) (J x) := by
  refine ⟨h.rotation x hx, ?_⟩
  simpa only [velocity, pow_succ, ← mul_assoc] using h.translation x hx

theorem mean (h : LocalBound J I o r B k)
    (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) (hz : ‖z - o‖ ≤ r) :
    Gauge o r (B * r ^ k) (centroidMotion J x y z) := by
  have hd := (((h.gauge hx).add (h.gauge hy)).add (h.gauge hz)).smul (1 / 3)
  exact hd.mono ((norm_nonneg _).trans hx) (by rw [abs_of_pos (by norm_num)]; exact le_of_eq (by ring))

theorem difference (h : LocalBound J I o r B k)
    (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) (hz : ‖z - o‖ ≤ r) :
    Gauge o r (B * r ^ k) (delta J x y z) := by
  have hu := (h.gauge hx).sub (h.gauge hz)
  have hv := (h.gauge hy).sub (h.gauge hz)
  refine ((hu.add hv).smul (1 / 6)).mono ((norm_nonneg _).trans hx) ?_
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  linarith only [(h.gauge hx).nonneg]

theorem two_bound (h : LocalBound J I o r B k) (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r)
    (b c : Label) :
    |two J x y (globalProbe x b) (globalProbe y c)| ≤
      336 * (B * r ^ k) * cost r b * cost r c := by
  have hd := (h.gauge hy).sub (h.gauge hx)
  rw [two, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (abs_add_le _ _).trans ((add_le_add (hd.first_bound hx hx hy b c)
    (hd.first_bound hy hx hy b c)).trans_eq (by ring))

private theorem flux_term (h : LocalBound J I o r B k)
    (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) (hz : ‖z - o‖ ≤ r) (b c d : Label) :
    |(rigidFlux (centroidMotion J x y z) x y z - I x y z) *
      triVolume (globalProbe x b) (globalProbe y c) (globalProbe z d)| ≤
      222 * (B * r ^ k) * cost r b * cost r c * cost r d := by
  have hr := (norm_nonneg _).trans hx
  have hD := (h.gauge hx).nonneg
  have hi := h.flux x y z hx hy hz
  rw [pow_add] at hi
  have hv := mul_le_mul_of_nonneg_left (volume_cost hr x y z b c d)
    (by positivity : 0 ≤ 37 * (B * r ^ k))
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add ((h.mean hx hy hz).flux_bound hx hy hz) hi)) (abs_nonneg _)).trans ?_
  linarith only [hv]

theorem three_bound (h : LocalBound J I o r B k)
    (hx : ‖x - o‖ ≤ r) (hy : ‖y - o‖ ≤ r) (hz : ‖z - o‖ ≤ r) (b c d : Label) :
    |three J I x y z (globalProbe x b) (globalProbe y c) (globalProbe z d)| ≤
      7458 * (B * r ^ k) * cost r b * cost r c * cost r d := by
  have h₁ := (h.difference hx hy hz).second_bound hx hy hx hy hz b c d
  have h₂ := (h.difference hy hz hx).second_bound hy hz hx hy hz b c d
  have h₃ := (h.difference hz hx hy).second_bound hz hx hx hy hz b c d
  unfold three
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃))
    (h.flux_term hx hy hz b c d)).trans_eq (by ring))

theorem coefficient (h : LocalBound J I o r B k) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (n : ℕ) {x : Fin n → Point 2} (hx : ∀ i, ‖x i - o‖ ≤ r) (b : Fin n → Label) :
    |Chain.coefficient J I n x b| ≤ 50000 * B * r ^ (k + steps b) := by
  rw [pow_add, ← cost_prod]
  have hc (i : Fin n) := cost_nonneg hr (b i)
  by_cases h₂ : n = 2
  · subst n
    rw [Fin.prod_univ_two]
    refine (h.two_bound (hx 0) (hx 1) (b 0) (b 1)).trans ?_
    have hpos := mul_nonneg (mul_nonneg hB (pow_nonneg hr k)) (mul_nonneg (hc 0) (hc 1))
    linarith only [hpos]
  by_cases h₃ : n = 3
  · subst n
    rw [Fin.prod_univ_three]
    refine (h.three_bound (hx 0) (hx 1) (hx 2) (b 0) (b 1) (b 2)).trans ?_
    have hpos := mul_nonneg (mul_nonneg hB (pow_nonneg hr k))
      (mul_nonneg (mul_nonneg (hc 0) (hc 1)) (hc 2))
    linarith only [hpos]
  rw [coefficient_zero h₂ h₃, abs_zero]
  exact mul_nonneg (by positivity)
    (mul_nonneg (pow_nonneg hr k) (Finset.prod_nonneg fun i _ => hc i))

end LocalBound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
