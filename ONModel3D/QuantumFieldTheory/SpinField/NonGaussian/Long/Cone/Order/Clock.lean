module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Weak

/-! The clock of one window on local bridges. Its moments converge to those of the potential, so the potential is bridged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window step Bridged)
open scoped ENNReal Topology

variable {𝒰 : Ultrafilter ℕ} {M : ℕ → Medium} {G f h κ κ₀ φ ψ w a b : Space → ℝ}
  {α s ρ₀ ρ₁ ρ δ C₀ : ℝ} {l m : List (Space → ℝ)}

theorem tail_step (U w b : Space → ℝ) (j : ℕ) :
    Flow.tail U (List.replicate j w) b = (step U w)^[j] (step U b 1) := by
  induction j with
  | zero =>
    funext x
    simp only [List.replicate_zero,Flow.tail,Function.iterate_zero,id_eq,step,Pi.one_apply,mul_one]
  | succ j ih =>
    funext x
    rw [Function.iterate_succ_apply',← ih]
    rfl

/-- The law of the clock of w on the bridges between two windows. -/
def Medium.clockLaw (M : Medium) (c : ℝ) (a b w : Space → ℝ) : Measure ℝ :=
  ∑ p : M.I × M.I, ENNReal.ofReal (c * (a (M.place p.1) / (M.volume^2 * M.unit)) * b (M.place p.2)) •
    (Marked.law M.graph M.q p.1 p.2).map fun t => M.spent w (t 0)

variable {c : ℝ}

theorem Medium.clock_finite (M : Medium) : IsFiniteMeasure (M.clockLaw c a b w) := by
  unfold clockLaw
  have h (p : M.I × M.I) := Marked.law_finite M.graph p.1 p.2 M.nonneg
  have h' (p : M.I × M.I) : IsFiniteMeasure ((Marked.law M.graph M.q p.1 p.2).map
    fun t => M.spent w (t 0)) := Measure.isFiniteMeasure_map ..
  have hs (p : M.I × M.I) := Measure.smul_finite ((Marked.law M.graph M.q p.1 p.2).map
    fun t => M.spent w (t 0)) (ENNReal.ofReal_ne_top (r := c * (a (M.place p.1) /
      (M.volume^2 * M.unit)) * b (M.place p.2)))
  infer_instance

theorem Medium.clock_nonneg (M : Medium) (hw : ∀ x, 0 ≤ w x) : M.clockLaw c a b w (Set.Iio 0) = 0 := by
  have hm : Measurable fun t : ℕ → M.I → ℝ => M.spent w (t 0) :=
    (M.continuous_spent w).measurable.comp (measurable_pi_apply 0)
  simp only [clockLaw,sum_apply,smul_apply,smul_eq_mul]
  refine Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ ?_
  rw [Measure.map_apply hm measurableSet_Iio]
  refine measure_mono_null (fun t ht => ?_) (ae_iff.mp (Marked.law_bound M.graph p.1 p.2 M.nonneg))
  exact fun h => absurd (M.spent_nonneg hw h.2) (not_le.mpr ht)

/-- The moments of the clock are joint readings with one repeated window. -/
theorem Medium.clock_moment (M : Medium) (hc : 0 ≤ c) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (j : ℕ) :
    Integrable (fun t => t^j) (M.clockLaw c a b w) ∧ (∫ t, t^j ∂M.clockLaw c a b w) =
      c * M.joint (fun x => a (M.place x) / (M.volume^2 * M.unit)) (List.replicate j w)
        fun x => b (M.place x) := by
  have hU : 0 < M.volume^2 * M.unit := mul_pos (pow_pos M.volume_pos 2) M.unit_pos
  have hm : Measurable fun t : ℕ → M.I → ℝ => M.spent w (t 0) :=
    (M.continuous_spent w).measurable.comp (measurable_pi_apply 0)
  have hpow : Measurable fun t : ℝ => t^j := measurable_id.pow_const j
  have hi (p : M.I × M.I) : Integrable (fun t => t^j)
      ((Marked.law M.graph M.q p.1 p.2).map fun t => M.spent w (t 0)) :=
    (integrable_map_measure hpow.aestronglyMeasurable hm.aemeasurable).mpr
      (integrable_end M.graph M.nonneg p.1 p.2 ((M.continuous_spent w).pow j))
  have hs (p : M.I × M.I) : Integrable (fun t => t^j) (ENNReal.ofReal (c * (a (M.place p.1) /
      (M.volume^2 * M.unit)) * b (M.place p.2)) • (Marked.law M.graph M.q p.1 p.2).map
        fun t => M.spent w (t 0)) := (hi p).smul_measure ENNReal.ofReal_ne_top
  have hcl (r : M.I → ℝ) : M.clocks (List.replicate j w) r = M.spent w r^j := by
    simp [clocks]
  refine ⟨integrable_finsetSum_measure.mpr fun p _ => hs p,?_⟩
  rw [clockLaw,integral_finsetSum_measure fun p _ => hs p,Fintype.sum_prod_type,joint,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_smul_measure,integral_map hm.aemeasurable hpow.aestronglyMeasurable,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hc (div_nonneg (ha _) hU.le)) (hb _)),smul_eq_mul]
  simp only [hcl]
  ring

theorem replicate_orders (j : ℕ) (w : Space → ℝ) (F : List (Space → ℝ) → ℝ≥0∞) :
    ((List.replicate j w).permutations.map F).sum = j.factorial * F (List.replicate j w) := by
  have h : (List.replicate j w).permutations.map F =
      List.replicate j.factorial (F (List.replicate j w)) := by
    rw [List.eq_replicate_iff,List.length_map,List.length_permutations,List.length_replicate]
    refine ⟨rfl,fun x hx => ?_⟩
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    rw [List.perm_replicate.mp (List.mem_permutations.mp hm)]
  rw [h,List.sum_replicate,nsmul_eq_mul]

/-- The clock of a window on local bridges has a limit law with the moments of the potential. -/
theorem Local.law (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G) (hα : 0 ≤ α) (hκ : Base κ ρ)
    (hρ : ρ₀ < ρ) (hw : Window w ρ₀) (ha : Window a ρ₀) (hb : Window b ρ₀) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ ∀ j : ℕ, Integrable (fun t => t^j) μ ∧
      (∫ t, t^j ∂μ) = (j.factorial:ℝ) *
        ∫ x, a x * ((step (fun x => α * G x) w)^[j] (step (fun x => α * G x) b 1)) x := by
  have hf (i : ℕ) : IsFiniteMeasure ((M i).clockLaw α a b w) := (M i).clock_finite
  have hU (i : ℕ) : 0 < (M i).volume^2 * (M i).unit :=
    mul_pos (pow_pos (M i).volume_pos 2) (M i).unit_pos
  obtain ⟨μ,hμ,hz,hm,_⟩ := State.limit_law (𝒰 := 𝒰) (μ := fun i => (M i).clockLaw α a b w)
    (L := fun j => (j.factorial:ℝ) * ∫ x, a x *
      ((step (fun x => α * G x) w)^[j] (step (fun x => α * G x) b 1)) x)
    (fun i => (M i).clock_nonneg hw.nonneg) (fun i j => ((M i).clock_moment hα ha.nonneg hb.nonneg j).1)
    fun j => by
      simp only [fun i => ((M i).clock_moment (w := w) hα ha.nonneg hb.nonneg j).2]
      have hl : Windows (List.replicate j w) ρ₀ := fun φ hφ => by
        rwa [List.eq_of_mem_replicate hφ]
      have hJ (i : ℕ) : 0 ≤ (M i).joint (fun x => a ((M i).place x) / ((M i).volume^2 * (M i).unit))
          (List.replicate j w) fun x => b ((M i).place x) :=
        (M i).joint_nonneg (fun _ => div_nonneg (ha.nonneg _) (hU i).le) (fun _ => hb.nonneg _)
          fun φ hφ => (hl φ hφ).nonneg
      have ht := ENNReal.Tendsto.const_mul (a := (j.factorial : ℝ≥0∞))
        (H.limit hG hα hκ (Window.mono ha hρ.le) hl hb hρ) (.inr (ENNReal.natCast_ne_top _))
      have hj (i : ℕ) : (j.factorial : ℝ≥0∞) * (M i).read ((M i).spot a) (List.replicate j w) b =
          ENNReal.ofReal ((M i).joint (fun x => a ((M i).place x) / ((M i).volume^2 * (M i).unit))
            (List.replicate j w) fun x => b ((M i).place x)) := by
        rw [(M i).joint_orders (fun _ => div_nonneg (ha.nonneg _) (hU i).le) (fun _ => hb.nonneg _)
          fun φ hφ => (hl φ hφ).nonneg,replicate_orders]
        rfl
      simp only [hj] at ht
      have hI : 0 ≤ ∫ x, a x * pot G (wave G (List.replicate j w) b) x := integral_nonneg fun x =>
        mul_nonneg (ha.nonneg x) (hG.pot_nonneg (hG.wave_window hl hb).nonneg x)
      have hr := (ENNReal.tendsto_toReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        ENNReal.ofReal_ne_top)).comp ht
      rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity),
        List.length_replicate] at hr
      simp only [Function.comp_def,ENNReal.toReal_ofReal (hJ _)] at hr
      convert hr.const_mul α using 2
      simp only [← tail_step,tail_wave,List.length_replicate]
      rw [show (∫ x, a x * (α^(j+1) * pot G (wave G (List.replicate j w) b) x)) =
        α^(j+1) * ∫ x, a x * pot G (wave G (List.replicate j w) b) x by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun x => by simp only; ring)]
      ring
  exact ⟨μ,hμ,hz,hm⟩

/-- Local inputs on every ball make the potential bridged. -/
theorem bridged (hG : Regular G) (hα : 0 ≤ α) (H : ∀ r : ℝ, ∃ (𝒰 : Ultrafilter ℕ) (M : ℕ → Medium)
    (C₀ ρ : ℝ) (κ : Space → ℝ), r < ρ ∧ Base κ ρ ∧ Local 𝒰 M G C₀ α r ρ) :
    Bridged fun x => α * G x := by
  intro w a b r hw ha hb
  obtain ⟨𝒰,M,C₀,ρ,κ,hρ,hκ,h⟩ := H r
  exact h.law hG hα hκ hρ hw ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
