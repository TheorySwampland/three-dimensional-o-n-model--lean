module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Near
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Slope
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.ShellFlux

/-! The kernels of an observable of charge one against itself, against one spin
and of the spin with itself satisfy the kernel bounds, with the constant of the
six reflected squares, reconnect/prefix.md (5), (7). The reading of a Laplace
window depends only on the even part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState Normal)
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction (Estimate)
open Radial (rad lap cutoff)
open Ratio (IsLocal evenPart turn sixfold own signal against wave)
open Duration (window)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β K : ℝ}
  {U : SpinConfiguration N → ℂ} {F G : SpinConfiguration N → ℝ} {m l : ℕ}

theorem lag_even (hr : IsReflectionPositiveState ν.toMeasure) (hF : MemLp F 2 ν.toMeasure)
    (hG : MemLp G 2 ν.toMeasure) (eF : ∀ σ, F (σ ∘ turn) = F σ) (eG : ∀ σ, G (σ ∘ turn) = G σ)
    (x : Site) : lag ν.toMeasure F G (Function.update x 0 (-x 0)) = lag ν.toMeasure F G x := by
  have h1 := QFTInfra.LatticeMaximalCorrelation.covariance_comp (turn_preserving hr) hF
    (QFTInfra.LatticeMaximalCorrelation.mem_shift hr x hG)
  refine Eq.trans ?_ h1
  have h2 : F ∘ (fun σ : SpinConfiguration N => σ ∘ turn) = F := funext eF
  have h3 : (QFTInfra.LatticeMaximalCorrelation.shift x G) ∘
      (fun σ : SpinConfiguration N => σ ∘ turn) =
      QFTInfra.LatticeMaximalCorrelation.shift (turn x) G := by
    funext σ
    change G _ = G _
    rw [← eG (QFTInfra.LatticeMaximalCorrelation.translate (turn x) σ)]
    congr 1
    funext y
    change σ (turn (x + y)) = σ (turn x + turn y)
    congr 1
    funext k
    by_cases hk : k = 0
    · subst hk; simp [turn]; ring
    · simp [turn,hk]
  rw [h2,h3]
  rfl

/-- The common setting: the observable is read in the box of radius `2 ^ m` and
its reflected squares are taken in the planes at distance `2 ^ (m+2)`. -/
theorem scale_card (m : ℕ) : 0 < 2*2^(m+2) ∧ 2*2^m ≤ 2*2^(m+2) ∧ 2^m ≤ 2^(m+2) ∧ 2*2^(m+2) = 2^(m+3) := by
  have h : 0 < 2^m := by positivity
  rw [pow_add,pow_add]
  omega

theorem sixfold_pos (hr : IsReflectionPositiveState ν.toMeasure) (hU : IsLocal i j U (2^m)) :
    0 ≤ sixfold ν U (2^(m+2)) := by
  have h := echo_nonneg (D := 2^(m+2)) hr hU (scale_card m).2.2.1
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => add_nonneg (h k).1 (h k).2)

theorem own_far (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hK : 0 < K)
    (he : Estimate (Spin N) K) (hU : IsLocal i j U (2^m)) :
    Far (own ν U) (4096 * K * sixfold ν U (2^(m+2))) (2*2^(m+2)) := by
  obtain ⟨hr,hs,_⟩ := Current.signed h
  obtain ⟨h1,h2,h3,_⟩ := scale_card m
  have hB := sixfold_pos hr hU
  have hc (c : Fin 2) := far_family (ι := Fin 2) (P := sixfold ν U (2^(m+2)) / (2^(m+2) : ℕ))
    (T := part (evenPart U)) hK he hr (fun c => part_ball (even_local hU) c) h1 h2 (by positivity)
    (fun c => even_priced hs hr hij hU h3 (by positivity) c) (b := c) (c := c)
    (lag_even hr (part_ball (even_local hU) c).memLp (part_ball (even_local hU) c).memLp
      (part_even (even_even U) c) (part_even (even_even U) c))
  have h4 := (hc 0).add (hc 1)
  rw [own_cross hs hij hU]
  convert h4 using 1
  · funext x
    simp only [cross,Fin.sum_univ_two,lag]
  · push_cast
    field_simp
    ring

theorem signal_far (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hK : 0 < K)
    (he : Estimate (Spin N) K) (hU : IsLocal i j U (2^m)) :
    ∃ A, Far (signal i j ν U) A (2*2^(m+2)) := by
  obtain ⟨hr,hs,_⟩ := Current.signed h
  obtain ⟨h1,h2,h3,_⟩ := scale_card m
  have hB := sixfold_pos hr hU
  have hc (c : Fin 2) := far_cross (P := sixfold ν U (2^(m+2)) / (2^(m+2) : ℕ))
    (Q := 750 / (2*2^(m+2) : ℕ)) hK he hr (part_ball (even_local hU) c)
    (part_ball (spin_local (i := i) (j := j) (2^m)) c) h1 h2 (by positivity) (by positivity)
    (even_priced hs hr hij hU h3 (by positivity) c) (spin_priced h hij (by positivity) c)
    (lag_even hr (part_ball (even_local hU) c).memLp
      (part_ball (spin_local (i := i) (j := j) (2^m)) c).memLp
      (part_even (even_even U) c) (part_even spin_even c))
  have h4 := (hc 0).add (hc 1)
  have h5 : signal i j ν U = fun x => lag ν.toMeasure (part (evenPart U) 0) (part (spin i j) 0) x +
      lag ν.toMeasure (part (evenPart U) 1) (part (spin i j) 1) x := by
    rw [signal_cross hs hij hU]
    funext x
    simp only [cross,Fin.sum_univ_two,lag]
  rw [h5]
  exact ⟨_,h4⟩

theorem charge_far (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ A, Far (charge i j 1 ν) A 2 := by
  obtain ⟨hr,hs,_⟩ := Current.signed h
  obtain ⟨K,hK,he⟩ := QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.estimate (Spin N)
  have hc (c : Fin 2) := far_family (ι := Fin 2) (P := 750 / (2*1 : ℕ)) (d := 2*1) (r := 1)
    (T := part (spin i j)) hK he hr (fun c => part_ball (spin_local 1) c) (by norm_num)
    (by norm_num) (by positivity) (fun c => spin_priced h hij one_pos c) (b := c) (c := c)
    (lag_even hr (part_ball (spin_local (i := i) (j := j) 1) c).memLp
      (part_ball (spin_local (i := i) (j := j) 1) c).memLp
      (part_even spin_even c) (part_even spin_even c))
  have h4 := (hc 0).add (hc 1)
  have h5 : charge i j 1 ν = fun x => lag ν.toMeasure (part (spin i j) 0) (part (spin i j) 0) x +
      lag ν.toMeasure (part (spin i j) 1) (part (spin i j) 1) x := by
    rw [charge_cross hs hij]
    funext x
    simp only [cross,Fin.sum_univ_two,lag]
  rw [h5]
  exact ⟨_,h4⟩

/-- The Laplace window is even, so it reads the even part. -/
theorem against_signal (hr : IsReflectionPositiveState ν.toMeasure) (hU : Continuous U) (l : ℕ) :
    against i j ν U (wave l) = (wave l).sum fun x c => c * signal i j ν U x := by
  have hint (f : SpinConfiguration N → ℝ) (hf : Continuous f) : Integrable f ν.toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz (x : Site) : Continuous fun σ : SpinConfiguration N => conj (coord i j (σ x)) :=
    Complex.continuous_conj.comp ((continuous_coord i j).comp (continuous_apply x))
  let g (x : Site) : ℝ := ∫ σ, (U σ * conj (coord i j (σ x))).re ∂ν.toMeasure
  have hg (x : Site) : Continuous fun σ : SpinConfiguration N => (U σ * conj (coord i j (σ x))).re :=
    Complex.continuous_re.comp (hU.mul (hz x))
  have h1 : against i j ν U (wave l) = (wave l).sum fun x c => c * g x := by
    rw [against,Finsupp.sum]
    simp only [g,← integral_const_mul]
    refine Eq.trans ?_ (integral_finsetSum _
      (f := fun x σ => wave l x * (U σ * conj (coord i j (σ x))).re)
      fun x _ => hint _ (continuous_const.mul (hg x)))
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [window,Finsupp.sum,map_sum,map_mul,Complex.conj_ofReal,Finset.mul_sum,Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm,Complex.re_ofReal_mul]
  have h2 (x : Site) : signal i j ν U x = (g x + g (turn x)) / 2 := by
    have hm := turn_preserving hr
    have h3 := integral_map hm.aemeasurable (hg (turn x)).aestronglyMeasurable (μ := ν.toMeasure)
    rw [hm.map_eq] at h3
    have h4 : Continuous fun σ : SpinConfiguration N =>
        (U (σ ∘ turn) * conj (coord i j ((σ ∘ turn) (turn x)))).re :=
      (hg (turn x)).comp turn_continuous
    change _ = ((∫ σ, (U σ * conj (coord i j (σ x))).re ∂ν.toMeasure) +
      ∫ σ, (U σ * conj (coord i j (σ (turn x)))).re ∂ν.toMeasure) / 2
    rw [h3,← integral_add (hint _ (hg x)) (hint _ h4),← integral_div,signal]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have h5 : (σ ∘ turn) (turn x) = σ x := congrArg σ (turn_twice x)
    simp only [h5,evenPart,Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,
      Complex.add_im]
    ring
  rw [h1,wave_sum l g le_rfl,wave_sum l _ le_rfl]
  have h6 : Cubic fun y : Site => cutoff ((2^l : ℕ) : ℝ) y / 2 := by
    have hsq (y z : Site) (h : Radial.square y = Radial.square z) :
        cutoff ((2^l : ℕ) : ℝ) y / 2 = cutoff ((2^l : ℕ) : ℝ) z / 2 := by
      rw [cutoff,cutoff,h]
    refine ⟨fun k y => hsq _ _ ?_,fun e y => hsq _ _ ?_⟩
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a = k
      · subst ha; simp
      · simp [ha]
    · exact Equiv.sum_comp e fun a => (y a : ℝ)^2
  have h7 : ∑ x ∈ box (2^(l+2)), lap (fun y => cutoff ((2^l : ℕ) : ℝ) y / 2) x * g (turn x) =
      ∑ x ∈ box (2^(l+2)), lap (fun y => cutoff ((2^l : ℕ) : ℝ) y / 2) x * g x := by
    refine Finset.sum_nbij' turn turn (fun x hx => turn_box hx) (fun x hx => turn_box hx)
      (fun x _ => turn_twice x) (fun x _ => turn_twice x) fun x _ => ?_
    rw [← h6.lap.flip 0 x]
    rfl
  have h8 (x : Site) : lap (fun y => cutoff ((2^l : ℕ) : ℝ) y / 2) x * signal i j ν U x =
      (lap (fun y => cutoff ((2^l : ℕ) : ℝ) y / 2) x * g x +
        lap (fun y => cutoff ((2^l : ℕ) : ℝ) y / 2) x * g (turn x)) / 2 := by rw [h2]; ring
  simp only [h8]
  rw [← Finset.sum_div,Finset.sum_add_distrib,h7]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
