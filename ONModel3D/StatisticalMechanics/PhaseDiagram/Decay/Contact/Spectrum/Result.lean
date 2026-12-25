module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Mass

/-! The spectral bounds of plateau/row.md (1) and plateau/tilted.md (2), (5) on all
finite ferromagnetic graphs with one constant. The bound of the masses without a
field is the limit of a vanishing field at a fixed amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open Filter MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped ComplexConjugate Topology

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j k : Fin N}
  {f : I → ℝ} {S : Finset I} {a t : ℝ}

/-- The mean of a factor with the weight of the field is continuous in the field. -/
theorem continuous_weighted (i : Fin N) (S : Finset I) (f : I → ℝ) {F : (I → Spin N) → ℝ}
    (hF : Continuous F) : Continuous fun t : ℝ =>
      ∫ σ, F σ * Real.exp (t * √2 * part i S f σ) ∂gibbs (exchange u v J) := by
  simp only [integral_gibbs_real]
  refine Complex.continuous_re.comp (continuous_cmean
    (continuous_exchange (u := u) (v := v) (J := J) N) (Complex.continuous_ofReal.comp ?_))
  exact (hF.comp continuous_snd).mul (((continuous_fst.mul continuous_const).mul
    ((continuous_part i S f).comp continuous_snd)).rexp)

theorem continuous_mass (i : Fin N) (S : Finset I) (f : I → ℝ) :
    Continuous fun t : ℝ => tiltMass (gibbs (exchange u v J)) i S f t := by
  simpa [tiltMass] using continuous_weighted (u := u) (v := v) (J := J) i S f
    (continuous_const (y := (1 : ℝ)))

variable [Nonempty I] (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hJ : ∀ e, 0 ≤ J e)

include hij hik hjk hJ

theorem core_lateral {C : ℝ} (hC : IsCoefficient C) (hf : ∀ x, 0 ≤ f x) (ha : 0 < a) (ht : 0 ≤ t)
    (x y : I) : core (gibbs (exchange u v J)) i j k S f 4 a t x y ≤
      C * 645120 * (lateral (gibbs (exchange u v J)) i j S f t x y + a ^ 2 *
        (reach (gibbs (exchange u v J)) i j S f x + reach (gibbs (exchange u v J)) i j S f y) ^ 2) ^ 4 := by
  rcases ht.eq_or_lt with rfl | ht
  swap
  · exact core_field hij hik hjk hJ hC hf ha ht x y
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have hP0 : tiltMass (gibbs (exchange u v J)) i S f 0 ≠ 0 := by
    rw [mass_eq i j]
    exact (one_pos.trans_le (one_le_load (u := u) (v := v) hij hJ (field_nonneg hf le_rfl)
      (field_nonneg hf le_rfl))).ne'
  have hP := (continuous_mass (u := u) (v := v) (J := J) i S f).tendsto 0
  have hc (z : I) : Continuous fun σ : I → Spin N => (σ z).val j :=
    (EuclideanSpace.proj j).continuous.comp (continuous_subtypeVal.comp (continuous_apply z))
  have hK : Tendsto (fun t => lateral (gibbs (exchange u v J)) i j S f t x y) (𝓝 0)
      (𝓝 (lateral (gibbs (exchange u v J)) i j S f 0 x y)) :=
    (((continuous_weighted (u := u) (v := v) (J := J) i S f ((hc x).mul (hc y))).tendsto 0).const_mul
      2).div hP hP0
  let A (t : ℝ) (σ : I → Spin N) : ℂ := coord i j (σ x) ^ 4 * conj (coord i j (σ y)) ^ 4 *
    Complex.exp ((√2 : ℂ) * (a * part i S f σ +
      Complex.I * (√(a ^ 2 - t ^ 2) : ℂ) * part k S f σ))
  have hz (z : I) : Continuous fun p : ℝ × (I → Spin N) => coord i j (p.2 z) :=
    (continuous_coord i j).comp ((continuous_apply z).comp continuous_snd)
  have hp (c : Fin N) : Continuous fun p : ℝ × (I → Spin N) => (part c S f p.2 : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_part c S f).comp continuous_snd)
  have hr : Continuous fun p : ℝ × (I → Spin N) => ((√(a ^ 2 - p.1 ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_const.sub (continuous_fst.pow 2)).sqrt)
  have hA : Continuous fun p : ℝ × (I → Spin N) => A p.1 p.2 :=
    (((hz x).pow 4).mul ((Complex.continuous_conj.comp (hz y)).pow 4)).mul
      (Complex.continuous_exp.comp (continuous_const.mul ((continuous_const.mul (hp i)).add
        ((continuous_const.mul hr).mul (hp k)))))
  have he (t : ℝ) (h : t < a) : core (gibbs (exchange u v J)) i j k S f 4 a t x y =
      (cmean (exchange u v J) (A t)).re / tiltMass (gibbs (exchange u v J)) i S f t := by
    rw [core, corr_gibbs]
    congr 3
    funext σ
    simp only [A, source, slope, ite_eq_right (not_le.mpr h)]
  have hF : Tendsto (fun t => (cmean (exchange u v J) (A t)).re /
      tiltMass (gibbs (exchange u v J)) i S f t) (𝓝 0)
        (𝓝 (core (gibbs (exchange u v J)) i j k S f 4 a 0 x y)) := by
    rw [he 0 ha]
    exact ((Complex.continuous_re.comp (continuous_cmean hH hA)).tendsto 0).div hP hP0
  refine le_of_tendsto_of_tendsto (hF.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    ((((hK.add_const _).pow 4).const_mul _).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ha)] with t ht hta
  rw [← he t hta]
  exact core_field hij hik hjk hJ hC hf ha ht x y

omit [Nonempty I] in
/-- The spectral bounds for one graph. -/
theorem bounds {C : ℝ} (hC0 : 0 ≤ C) (hC : IsCoefficient C) :
    Bounds (Real.exp 1 + C * 645120) (gibbs (N := N) (exchange u v J)) i j k S := by
  have hC' : 0 ≤ C * 645120 := by positivity
  rcases isEmpty_or_nonempty I with h | h
  · exact ⟨fun x => isEmptyElim x, fun _ _ x => isEmptyElim x, fun _ _ x => isEmptyElim x,
      fun f _ B => by simp [touch, Finset.eq_empty_of_isEmpty B], fun _ _ _ _ x => isEmptyElim x,
      fun _ _ _ _ x => isEmptyElim x, fun _ _ _ _ x => isEmptyElim x,
      fun _ _ _ _ _ _ x => isEmptyElim x⟩
  refine ⟨kernel_nonneg hij hJ, fun f hf => reach_nonneg hij hJ hf, fun f hf => loss_nonneg hij hJ hf,
    fun f hf => touch_le hij hJ hf, fun f hf t ht => lateral_nonneg hij hik hjk hJ hf ht,
    fun f hf t ht => lateral_row hij hJ hf ht, fun f hf t ht x y => ?_, fun f hf a t ha ht x y => ?_⟩
  · have hn := add_nonneg (kernel_nonneg (u := u) (v := v) hij hJ x y) (mul_nonneg (sq_nonneg t)
      (mul_nonneg (reach_nonneg (u := u) (v := v) (S := S) hij hJ hf x)
        (reach_nonneg (u := u) (v := v) (S := S) hij hJ hf y)))
    exact (lateral_le hij hJ hf ht x y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC') hn)
  · exact (core_lateral hij hik hjk hJ hC hf ha ht x y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos 1).le) (by positivity))

omit [Fintype I] [Fintype E] [Nonempty I] hij hik hjk hJ in
/-- The spectral bounds for every number of components. For fewer than three
components there are no three distinct axes. -/
theorem spectral (N : ℕ+) : Spectral N := by
  obtain ⟨C, hC0, hC⟩ := exists_coeff_bound 8 4
  exact ⟨Real.exp 1 + C * 645120, by positivity, fun _ _ _ _ _ _ _ hJ _ _ _ hij hik hjk _ =>
    bounds hij hik hjk hJ hC0 hC⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
