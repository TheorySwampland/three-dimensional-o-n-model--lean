module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Polar
public import ONModel3D.StatisticalMechanics.LeeYang.Mark
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Polar coordinates at every site of a finite graph, continuity/real-wick.md,
lines 51–54. The amplitudes run over the whole line, so later even functions of
the amplitudes are integrated without a boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Set Function FixedCenter.Large.Radial LeeYang
open scoped ENNReal

variable {V : Type*} [Fintype V] {N : ℕ+}

/-- The integral of a product of nonnegative functions of the coordinates. -/
theorem lintegral_pi_prod {X : V → Type*} [∀ x, MeasurableSpace (X x)] {μ : ∀ x, Measure (X x)}
    [∀ x, SigmaFinite (μ x)] {f : ∀ x, X x → ℝ≥0∞} (hf : ∀ x, Measurable (f x)) :
    ∫⁻ y, ∏ x, f x (y x) ∂Measure.pi μ = ∏ x, ∫⁻ t, f x t ∂μ x := by
  have h (n : ℕ) : ∀ {X : Fin n → Type _} [∀ x, MeasurableSpace (X x)] {μ : ∀ x, Measure (X x)}
      [∀ x, SigmaFinite (μ x)] {f : ∀ x, X x → ℝ≥0∞}, (∀ x, Measurable (f x)) →
        ∫⁻ y, ∏ x, f x (y x) ∂Measure.pi μ = ∏ x, ∫⁻ t, f x t ∂μ x := by
    induction n with
    | zero => intro X _ μ _ f _; simp
    | succ n ih =>
      intro X _ μ _ f hf
      have hg : Measurable fun y : ∀ x : Fin n, X x.succ => ∏ x, f x.succ (y x) :=
        Finset.measurable_prod _ fun x _ => (hf _).comp (measurable_pi_apply x)
      have h1 := lintegral_prod_mul (μ := μ 0) (ν := Measure.pi fun x : Fin n => μ x.succ)
        (hf 0).aemeasurable hg.aemeasurable
      rw [ih fun x => hf x.succ] at h1
      rw [Fin.prod_univ_succ, ← h1,
        ← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _)]
      refine lintegral_congr fun y => ?_
      rw [Fin.prod_univ_succ]
      exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ => rfl)
  let e := (Fintype.equivFin V).symm
  rw [← (measurePreserving_piCongrLeft μ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _), ← e.prod_comp, ← h _ fun x => hf (e x)]
  refine lintegral_congr fun y => ?_
  rw [← e.prod_comp]
  simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- A density on every factor of a finite product. -/
theorem pi_withDensity {X : V → Type*} [∀ x, MeasurableSpace (X x)] {μ : ∀ x, Measure (X x)}
    [∀ x, SigmaFinite (μ x)] {f : ∀ x, X x → ℝ≥0∞} (hf : ∀ x, Measurable (f x))
    [∀ x, SigmaFinite ((μ x).withDensity (f x))] :
    Measure.pi (fun x => (μ x).withDensity (f x)) =
      (Measure.pi μ).withDensity fun y => ∏ x, f x (y x) := by
  refine Measure.pi_eq fun s hs => ?_
  have hp : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hp, ← lintegral_indicator hp]
  have e : (univ.pi s).indicator (fun y => ∏ x, f x (y x)) =
      fun y => ∏ x, (s x).indicator (f x) (y x) := by
    funext y
    by_cases hy : y ∈ univ.pi s
    · rw [indicator_of_mem hy]
      exact Finset.prod_congr rfl fun x _ => (indicator_of_mem (hy x (mem_univ x)) _).symm
    · rw [indicator_of_notMem hy]
      simp only [mem_pi, mem_univ, true_implies, not_forall] at hy
      obtain ⟨x, hx⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ x) (indicator_of_notMem hx _)).symm
  rw [e, lintegral_pi_prod fun x => (hf x).indicator (hs x)]
  exact Finset.prod_congr rfl fun x _ => by
    rw [lintegral_indicator (hs x), withDensity_apply _ (hs x)]

/-- The density of one amplitude. -/
def radial (N : ℕ+) (r : ℝ) : ℝ := |r| ^ ((N : ℕ) - 1)

theorem radial_nonneg (r : ℝ) : 0 ≤ radial N r := pow_nonneg (abs_nonneg r) _

theorem continuous_radial : Continuous (radial N) := continuous_abs.pow _

/-- Integration over the space with an amplitude of either sign. -/
theorem polar_line {F : SpinSpace N → ℝ} (hF : Integrable F) :
    ∫ x, F x = area N / 2 * ∫ r : ℝ, radial N r * ∫ s : Spin N, F (|r| • s.val) ∂sphereLaw N := by
  obtain ⟨-, h⟩ := polar hF
  have h1 := integral_comp_abs (f := fun r => r ^ ((N : ℕ) - 1) *
    ∫ s : Spin N, F (r • s.val) ∂sphereLaw N)
  rw [h]
  simp only [radial]
  rw [h1]
  ring

theorem integrable_line {F : SpinSpace N → ℝ} (hF : Integrable F) :
    Integrable fun r : ℝ => radial N r * ∫ s : Spin N, F (|r| • s.val) ∂sphereLaw N := by
  obtain ⟨h, -⟩ := polar hF
  let f (r : ℝ) : ℝ := r ^ ((N : ℕ) - 1) * ∫ s : Spin N, F (r • s.val) ∂sphereLaw N
  have h1 : IntegrableOn (fun r => f |r|) (Ioi 0) :=
    h.congr_fun (fun r (hr : 0 < r) => by simp only [f, abs_of_pos hr]) measurableSet_Ioi
  have h2 : IntegrableOn (fun r => f |r|) (Iio 0) := by
    have h3 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun r => f |r|) (s := Ioi 0)
    have e : (Neg.neg ⁻¹' Ioi (0:ℝ)) = Iio 0 := by
      ext r
      simp
    rw [e] at h3
    refine (h3.mpr h1).congr_fun (fun r _ => ?_) measurableSet_Iio
    simp only [Function.comp, abs_neg]
  have h4 := (h2.congr_set_ae Iio_ae_eq_Iic.symm).union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at h4

/-- The law of one amplitude. -/
def amplitude (N : ℕ+) : Measure ℝ :=
  volume.withDensity fun r => ENNReal.ofReal (area N / 2 * radial N r)

theorem measurable_amplitude : Measurable fun r => ENNReal.ofReal (area N / 2 * radial N r) :=
  (continuous_const.mul continuous_radial).measurable.ennreal_ofReal

instance : SigmaFinite (amplitude N) := by
  unfold amplitude
  infer_instance

/-- The vector with an amplitude and a direction. -/
def join (p : ℝ × Spin N) : SpinSpace N := |p.1| • p.2.val

theorem continuous_join : Continuous (join (N := N)) :=
  (continuous_abs.comp continuous_fst).smul (continuous_subtypeVal.comp continuous_snd)

theorem map_join : ((amplitude N).prod (sphereLaw N)).map join = volume := by
  have key {A : Set (SpinSpace N)} (hA : MeasurableSet A) (hv : volume A < ∞) :
      ((amplitude N).prod (sphereLaw N)).map join A = volume A := by
    have hF : Integrable (A.indicator fun _ : SpinSpace N => (1:ℝ)) :=
      (integrable_indicator_iff hA).mpr (integrableOn_const hv.ne)
    have h1 := polar_line hF
    have h2 := (integrable_line hF).const_mul (area N / 2)
    have hs (r : ℝ) : ∫ s : Spin N, A.indicator (fun _ => (1:ℝ)) (|r| • s.val) ∂sphereLaw N =
        (sphereLaw N).real {s | |r| • s.val ∈ A} := by
      have hm : MeasurableSet {s : Spin N | |r| • s.val ∈ A} :=
        (continuous_subtypeVal.const_smul |r|).measurable hA
      rw [← integral_indicator_one hm]
      rfl
    simp only [hs] at h1 h2
    have h3 : (0:ℝ) ≤ area N / 2 := (half_pos area_pos).le
    rw [Measure.map_apply continuous_join.measurable hA,
      Measure.prod_apply (continuous_join.measurable hA), amplitude,
      lintegral_withDensity_eq_lintegral_mul _ measurable_amplitude
        (measurable_measure_prodMk_left (continuous_join.measurable hA))]
    have e (r : ℝ) : ((fun r => ENNReal.ofReal (area N / 2 * radial N r)) * fun r =>
        sphereLaw N (Prod.mk r ⁻¹' (join ⁻¹' A))) r =
          ENNReal.ofReal (area N / 2 * (radial N r * (sphereLaw N).real {s | |r| • s.val ∈ A})) := by
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg h3 (radial_nonneg r)), Pi.mul_apply,
        ofReal_measureReal]
      rfl
    rw [lintegral_congr e, ← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun r =>
      mul_nonneg h3 (mul_nonneg (radial_nonneg r) measureReal_nonneg)), integral_const_mul, ← h1,
      show ∫ x, A.indicator (fun _ => (1:ℝ)) x = volume.real A from integral_indicator_one hA,
      ofReal_measureReal hv.ne]
  refine Measure.ext_of_iUnion_eq_univ (s := fun n : ℕ => Metric.ball (0 : SpinSpace N) n)
    (Metric.iUnion_ball_nat 0) fun n => Measure.ext fun A hA => ?_
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  exact key (hA.inter measurableSet_ball)
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top)

/-- The amplitudes at all sites and the directions at all sites. -/
def joined (p : (V → ℝ) × (V → Spin N)) (x : V) : SpinSpace N := |p.1 x| • (p.2 x).val

/-- Polar coordinates at every site. -/
theorem integral_joined {g : (V → SpinSpace N) → ℝ} (hg : Integrable g) :
    ∫ y, g y = (area N / 2) ^ Fintype.card V *
      ∫ r : V → ℝ, (∏ x, radial N (r x)) * ∫ σ, g (joined (r, σ)) ∂prior V N := by
  have : SigmaFinite (((amplitude N).prod (sphereLaw N)).map join) := by
    rw [map_join]
    infer_instance
  have h1 : MeasurePreserving (fun (p : V → ℝ × Spin N) x => join (p x))
      (Measure.pi fun _ : V => (amplitude N).prod (sphereLaw N)) volume := by
    have h := measurePreserving_pi (fun _ : V => (amplitude N).prod (sphereLaw N))
      (fun _ : V => (volume : Measure (SpinSpace N))) (f := fun _ => join)
        fun _ => ⟨continuous_join.measurable, map_join⟩
    exact h
  have h2 := (measurePreserving_arrowProdEquivProdArrow ℝ (Spin N) V (fun _ => amplitude N)
    (fun _ => sphereLaw N)).symm
  have h3 : MeasurePreserving (joined (V := V) (N := N))
      ((Measure.pi fun _ : V => amplitude N).prod (prior V N)) volume := h1.comp h2
  have h4 : Integrable (fun p => g (joined p))
      ((Measure.pi fun _ : V => amplitude N).prod (prior V N)) :=
    h3.integrable_comp_of_integrable hg
  have hm : Measurable fun r : V → ℝ => ∏ x, ENNReal.ofReal (area N / 2 * radial N (r x)) :=
    Finset.measurable_prod _ fun x _ => measurable_amplitude.comp (measurable_pi_apply x)
  have hd : (Measure.pi fun _ : V => amplitude N) =
      volume.withDensity fun r : V → ℝ => ∏ x, ENNReal.ofReal (area N / 2 * radial N (r x)) := by
    have : ∀ _ : V, SigmaFinite ((volume : Measure ℝ).withDensity
      fun r => ENNReal.ofReal (area N / 2 * radial N r)) := fun _ => by
        change SigmaFinite (amplitude N)
        infer_instance
    exact pi_withDensity (μ := fun _ : V => (volume : Measure ℝ)) fun _ => measurable_amplitude
  have h5 := h4.1
  rw [← h3.map_eq, integral_map h3.measurable.aemeasurable (by rw [h3.map_eq]; exact hg.1),
    integral_prod _ h4, hd, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun r => ENNReal.prod_lt_top fun x _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  have e : (∏ x, ENNReal.ofReal (area N / 2 * radial N (r x))).toReal =
      (area N / 2) ^ Fintype.card V * ∏ x, radial N (r x) := by
    rw [ENNReal.toReal_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => ENNReal.toReal_ofReal
      (mul_nonneg (half_pos area_pos).le (radial_nonneg _))
  simp only [e, smul_eq_mul, mul_assoc]

/-- The coordinates of all vectors. -/
def flatten (y : V → SpinSpace N) (p : V × Fin N) : ℝ := y p.1 p.2

theorem flatten_preserving : MeasurePreserving (flatten (V := V) (N := N)) := by
  have h1 : MeasurePreserving (fun (y : V → SpinSpace N) x => (y x).ofLp) :=
    volume_preserving_pi fun _ : V => PiLp.volume_preserving_ofLp (Fin N)
  have h2 : MeasurePreserving (fun (z : V → Fin N → ℝ) (p : V × Fin N) => z p.1 p.2) := by
    have hm : Measurable fun (z : V → Fin N → ℝ) (p : V × Fin N) => z p.1 p.2 := by fun_prop
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have e : (fun (z : V → Fin N → ℝ) (p : V × Fin N) => z p.1 p.2) ⁻¹' univ.pi s =
        univ.pi fun x => univ.pi fun k => s (x, k) := by
      ext z
      simp [mem_pi]
    rw [e, volume_pi_pi, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun x _ => volume_pi_pi _
  exact h2.comp h1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
