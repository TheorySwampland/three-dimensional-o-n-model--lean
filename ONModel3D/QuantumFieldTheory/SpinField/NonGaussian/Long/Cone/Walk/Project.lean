module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Shadow

/-! Compare the positions in space with the line walk of their heights. A walk confined below a plane has no more mass than the confined line walk, and the mass above a plane after a fixed number of steps is exactly that of the line walk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

variable {U k : Space → ℝ≥0∞} {c : ℝ≥0∞} {S : Set Space} {x e e' : Space} {t L : ℝ} {n : ℕ}

theorem below_cons (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ) (L : ℝ) :
    path μ (n+1) (below (n+1) L) =
      ∫⁻ a, (Iio L).indicator (fun a => path μ n (below n (L-a))) a ∂μ := by
  rw [← lintegral_indicator_one (measurable_below (n+1) L),
    lintegral_cons μ (measurable_one.indicator (measurable_below (n+1) L))]
  refine lintegral_congr fun a => ?_
  by_cases ha : a < L
  · rw [indicator_of_mem (mem_Iio.mpr ha),← lintegral_indicator_one (measurable_below n (L-a))]
    refine lintegral_congr fun y => ?_
    have he : (Fin.cons a y : Fin (n+1) → ℝ) ∈ below (n+1) L ↔ y ∈ below n (L-a) := by
      constructor
      · intro h j hj hn
        have := h (j+1) (by omega) (by omega)
        rw [pos_cons] at this
        linarith only [this]
      · intro h j hj hn
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj.ne'
        rw [pos_cons]
        rcases j.eq_zero_or_pos with rfl | hj'
        · rwa [pos_zero,add_zero]
        · linarith only [h j hj' (by omega)]
    by_cases hy : y ∈ below n (L-a)
    · rw [indicator_of_mem hy,indicator_of_mem (he.mpr hy)]
      rfl
    · rw [indicator_of_notMem hy,indicator_of_notMem (fun h => hy (he.mp h))]
  · rw [indicator_of_notMem (fun h => ha (mem_Iio.mp h))]
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    refine indicator_of_notMem (fun h => ha ?_) _
    have := h (0+1) zero_lt_one (by omega)
    rwa [pos_cons,pos_zero,add_zero] at this

theorem high_cons (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ) (t : ℝ) :
    path μ (n+1) {y | t ≤ pos y (n+1)} = ∫⁻ a, path μ n {y | t-a ≤ pos y n} ∂μ := by
  have hm (n : ℕ) (t : ℝ) : MeasurableSet {y : Fin n → ℝ | t ≤ pos y n} :=
    measurableSet_le measurable_const (measurable_pos n)
  rw [← lintegral_indicator_one (hm (n+1) t),lintegral_cons μ (measurable_one.indicator (hm (n+1) t))]
  refine lintegral_congr fun a => ?_
  rw [← lintegral_indicator_one (hm n (t-a))]
  refine lintegral_congr fun y => ?_
  simp only [indicator,mem_ofPred_eq,pos_cons,sub_le_iff_le_add',Pi.one_apply]

theorem measurable_low (μ : Measure ℝ) (n : ℕ) : Measurable fun L => path μ n (below n L) :=
  Monotone.measurable fun _ _ h => measure_mono fun _ hx j hj hn => (hx j hj hn).trans_le h

theorem measurable_high (μ : Measure ℝ) (n : ℕ) :
    Measurable fun t => path μ n {y | t ≤ pos y n} :=
  Antitone.measurable fun _ _ h => measure_mono fun _ hx => h.trans hx

theorem Step.project [SigmaFinite (shadow k e)] (h : Step U k c) (hS : MeasurableSet S)
    (hs : ∀ y ∈ S, height e y < L) (n m : ℕ) :
    (∫⁻ y, path (shadow k e) m (below m (L-height e y)) ∂occupy k S x n) ≤
      path (shadow k e) (m+n) (below (m+n) (L-height e x)) := by
  have hm (m : ℕ) : Measurable fun y => path (shadow k e) m (below m (L-height e y)) :=
    (measurable_low _ m).comp (measurable_const.sub (measurable_height e))
  induction n generalizing m with
  | zero => rw [occupy_zero (hm m),add_zero]
  | succ n ih =>
    rw [occupy_succ h.measurable hS (hm m)]
    refine le_trans (lintegral_mono fun z => ?_) ((ih (m+1)).trans_eq (by rw [add_right_comm,add_assoc]))
    have hz : Measurable fun a => path (shadow k e) m (below m (L-height e z-a)) :=
      (measurable_low _ m).comp (measurable_const.sub measurable_id)
    rw [below_cons,lintegral_shadow h.measurable e (hz.indicator measurableSet_Iio),average_shift]
    refine lintegral_mono fun y => mul_le_mul_right ?_ _
    by_cases hy : y+z ∈ S
    · have hl := hs _ hy
      rw [height_add] at hl
      rw [indicator_of_mem hy,indicator_of_mem (show height e y ∈ Iio (L-height e z) by
        simp only [mem_Iio]; linarith only [hl])]
      simp only [height_add,sub_sub]
      rw [add_comm (height e y)]
    · rw [indicator_of_notMem hy]
      exact zero_le

theorem Step.confined [SigmaFinite (shadow k e)] (h : Step U k c) (hS : MeasurableSet S)
    (hs : ∀ y ∈ S, height e y < L) (n : ℕ) :
    occupy k S x n univ ≤ path (shadow k e) n (below n (L-height e x)) := by
  have hh := h.project hS hs (x := x) n 0
  rw [zero_add] at hh
  refine le_trans ?_ hh
  rw [← lintegral_one]
  refine lintegral_mono fun y => ?_
  have he : below 0 (L-height e y) = univ := eq_univ_of_forall fun x j hj hn => by omega
  rw [he,Measure.pi_univ]
  simp

theorem Step.high [SigmaFinite (shadow k e)] (h : Step U k c) (n m : ℕ) :
    (∫⁻ y, path (shadow k e) m {z | t-height e y ≤ pos z m} ∂occupy k univ x n) =
      path (shadow k e) (m+n) {z | t-height e x ≤ pos z (m+n)} := by
  have hm (m : ℕ) : Measurable fun y => path (shadow k e) m {z | t-height e y ≤ pos z m} :=
    (measurable_high _ m).comp (measurable_const.sub (measurable_height e))
  induction n generalizing m with
  | zero => rw [occupy_zero (hm m),add_zero]
  | succ n ih =>
    rw [occupy_succ h.measurable .univ (hm m),show m+(n+1) = m+1+n by omega,← ih (m+1)]
    refine lintegral_congr fun z => ?_
    have hz : Measurable fun a => path (shadow k e) m {y | t-height e z-a ≤ pos y m} :=
      (measurable_high _ m).comp (measurable_const.sub measurable_id)
    rw [high_cons,lintegral_shadow h.measurable e hz,indicator_univ,average_shift]
    refine lintegral_congr fun y => ?_
    simp only [height_add,sub_sub]
    rw [add_comm (height e y)]

theorem Step.crossed [SigmaFinite (shadow k e)] (h : Step U k c) (n : ℕ) :
    occupy k univ 0 n {y | t ≤ height e y} = path (shadow k e) n {z | t ≤ pos z n} := by
  have hh := h.high (e := e) (x := 0) (t := t) n 0
  rw [zero_add,show height e 0 = 0 from inner_zero_right _,sub_zero] at hh
  rw [← hh,← lintegral_indicator_one (measurableSet_le measurable_const (measurable_height e))]
  refine lintegral_congr fun y => ?_
  by_cases hy : t ≤ height e y
  · rw [indicator_of_mem hy,show {z : Fin 0 → ℝ | t-height e y ≤ pos z 0} = univ from
      eq_univ_of_forall fun z => by simpa using hy,Measure.pi_univ]
    simp
  · rw [indicator_of_notMem hy,show {z : Fin 0 → ℝ | t-height e y ≤ pos z 0} = ∅ from
      eq_empty_of_forall_notMem fun z hz => hy (by simpa using hz),measure_empty]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
