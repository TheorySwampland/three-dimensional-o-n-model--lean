module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scale

/-! The thermal insertion on a moving sphere. Pythagoras controls
the full change of the predicted harmonic vector between any two
radii from the change of the squared one-end norms. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}
    {x y : ℕ → Vector ν} {w : Magnetic Q} {L : Line Q} {a e : ℝ}

theorem Strong.perturb (h : Strong hS f hup x w)
    (he : Tendsto (fun i => ‖y i - x i‖) atTop (𝓝 0)) :
    Strong hS f hup y w := by
  intro ε hε
  obtain ⟨F,hF,hF'⟩ := h _ (half_pos hε)
  refine ⟨F,hF.trans (half_lt_self hε),?_⟩
  filter_upwards [hF',he.eventually_lt_const (half_pos hε)] with i hi hj
  rw [← dist_eq_norm] at hi hj ⊢
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hj hi).trans_eq (add_halves ε))

theorem Strong.const_smul (h : Strong hS f hup x w) (c : ℝ) :
    Strong hS f hup (fun i => c • x i) (c • w) := by
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := exists_pos_mul_lt hε ‖c‖
  obtain ⟨F,hF,hF'⟩ := h _ hδ
  refine ⟨c • F,?_,?_⟩
  · have he : probe Q (c • F) = c • probe Q F :=
      map_smul (BoundedContinuousFunction.toLp 2 Q.toMeasure ℝ) _ _
    rw [he, ← smul_sub, norm_smul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hF.le (norm_nonneg _)) hc
  · filter_upwards [hF'] with i hi
    have he (d : Spacing) : read ν hS f d (c • F) = c • read ν hS f d F :=
      map_smul (ContinuousMap.toLp 2 ν.toMeasure ℝ) c (sample ν hS f d F)
    rw [he, ← smul_sub, norm_smul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi.le (norm_nonneg _)) hc

theorem Strong.smul (h : Strong hS f hup x w)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) {t : ℕ → ℝ} {c : ℝ} (ht : Tendsto t atTop (𝓝 c)) :
    Strong hS f hup (fun i => t i • x i) (c • w) := by
  refine (h.const_smul c).perturb ?_
  have hh := (ht.sub (tendsto_const_nhds (x := c))).norm.mul (h.norm hc)
  simpa only [sub_self, norm_zero, zero_mul, ← sub_smul, norm_smul] using hh

theorem P_difference_sq (hν : IsFreeBoundaryState betaChi ν) (r s : ℝ) :
    ‖P ν r 0 - P ν s 0‖ ^ 2 = |D ν r ^ 2 - D ν s ^ 2| := by
  have he {r s : ℝ} (hrs : r ≤ s) :
      ‖P ν r 0 - P ν s 0‖ ^ 2 = |D ν r ^ 2 - D ν s ^ 2| := by
    have hle := pow_le_pow_left₀ (D_pos hν _).le (D_antitone hν hrs) 2
    rw [norm_sub_sq_real, inner_nested hν hrs, norm_P hν, norm_P hν,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    ring
  rcases le_total r s with hr | hs
  · exact he hr
  · rw [norm_sub_rev, abs_sub_comm]
    exact he hs

variable (h : Realizes ν hS f hup L) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (hd : L.Dimension e) (ha : 0 < a)

include h hν hu hc hd ha in
theorem Realizes.wall_over_unit {v : ℕ → ℝ}
    (hv : Tendsto (fun i => v i / u i) atTop (𝓝 a)) :
    Tendsto (fun i => D ν (v i) / Unit.p ν (u i)) atTop (𝓝 (a ^ (-e))) := by
  have ht := (h.moving_D hν hc hd ha hv).div (h.calibration hν hu hc) one_ne_zero
  rw [div_one] at ht
  exact ht.congr fun _ => div_div_div_cancel_right₀ (D_pos hν _).ne' _ _

include h hν hu hc hd ha in
theorem Realizes.wall_perturb {v t : ℕ → ℝ}
    (hv : Tendsto (fun i => v i / u i) atTop (𝓝 a))
    (ht : Tendsto (fun i => t i / u i) atTop (𝓝 a)) :
    Tendsto (fun i => ‖(Unit.p ν (u i))⁻¹ • P ν (v i) 0 -
      (Unit.p ν (u i))⁻¹ • P ν (t i) 0‖) atTop (𝓝 0) := by
  have hh := (((h.wall_over_unit hν hu hc hd ha hv).pow 2).sub
    ((h.wall_over_unit hν hu hc hd ha ht).pow 2)).abs.sqrt
  rw [sub_self, abs_zero, Real.sqrt_zero] at hh
  refine hh.congr fun i => ?_
  rw [div_pow, div_pow, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (Unit.p ν (u i))),
    Real.sqrt_div (abs_nonneg _), Real.sqrt_sq (Unit.p_nonneg ν _),
    ← P_difference_sq hν, Real.sqrt_sq (norm_nonneg _), ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Unit.p_pos hν _)), inv_mul_eq_div]

include hν hu hc hd ha in
theorem Directed.insertion (h : Directed ν hS f hup L) {v : ℕ → ℝ}
    (hv : Tendsto (fun i => v i / u i) atTop (𝓝 a)) :
    Strong hS f hup (fun i => (Unit.p ν (u i))⁻¹ • P ν (v i) 0)
      (a ^ (-e) • L.sphere (4*a)) := by
  have ht : Tendsto (fun i => width (4*a) (u i) / u i) atTop (𝓝 a) := by
    refine tendsto_const_nhds.congr fun i => ?_
    have hn : (u i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hup i)).ne'
    unfold width
    field_simp
  have hw := h.realizes.wall_over_unit hν hu hc hd ha ht
  have hh := (h (4*a) (by positivity)).smul hc hw
  refine hh.perturb ?_
  refine (h.realizes.wall_perturb hν hu hc hd ha hv ht).congr fun i => ?_
  rw [near, direction, smul_smul, div_eq_mul_inv, mul_comm (D ν _), mul_assoc,
    mul_inv_cancel₀ (D_pos hν _).ne', mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
