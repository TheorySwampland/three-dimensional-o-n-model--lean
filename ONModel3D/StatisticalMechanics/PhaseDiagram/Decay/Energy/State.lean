module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Layer

/-! The lattice bounds of summable/laplacian.md (2), (3) for the covariance of
every one-site observable of a reflection positive state, and for the two-point
function of one planar coordinate in a boundary state with any number of
components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory
open Infrared (step)
open Radial (rad lap)
open QFTInfra.LatticeMaximalCorrelation
open QuantumFieldTheory.SpinField.OrderedPhase.Spectral (corr layer_form_nonneg)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem corr_motion (hr : IsReflectionPositiveState ν.toMeasure) (A : C(Spin N,ℝ))
    (e : Equiv.Perm (Fin 3)) {ε : Fin 3 → ℤ} (hε : ∀ k, ε k = 1 ∨ ε k = -1) (x : Site) :
    corr ν A (motion e ε x) = corr ν A x := by
  have hm := hr.cubic e ε hε
  have hc : Continuous fun σ : SpinConfiguration N => A (σ 0) * A (σ x) :=
    (A.continuous.comp (continuous_apply 0)).mul (A.continuous.comp (continuous_apply x))
  have hi := integral_map hm.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq] at hi
  have h0 : signedPermutation e ε 0 = 0 := by
    funext k
    simp [signedPermutation]
  simp only [Function.comp_apply,h0] at hi
  exact hi.symm

theorem corr_cubic (hr : IsReflectionPositiveState ν.toMeasure) (A : C(Spin N,ℝ)) :
    Cubic (corr ν A) where
  flip i x := by
    rw [← corr_motion hr A (.refl _) (ε := fun k => if k = i then -1 else 1)
      (by intro k; by_cases h : k = i <;> simp [h]) x]
    congr 1
    funext k
    by_cases h : k = i <;> simp [motion,h]
  perm e x := by
    rw [← corr_motion hr A e (ε := fun _ => 1) (fun _ => .inl rfl) x]
    congr 1
    funext k
    simp [motion]

theorem corr_positive (hr : IsReflectionPositiveState ν.toMeasure) (A : C(Spin N,ℝ)) (v : Side) :
    Positive 0 (corr ν A) v := by
  intro f hf n
  have hi : (form (corr ν A) v n f f) = ∑ x : ↥f.support, ∑ y : ↥f.support,
      f x * f y * corr ν A (v.meet x y + n • v.normal) := by
    rw [form_apply,Finsupp.sum,← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finsupp.sum,← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
  rw [hi]
  cases v
  · have h := layer_form_nonneg hr.stationary A (hr.axis 0 (-(n:ℤ))) (fun x : ↥f.support => x.val)
      (fun x => f x) fun x => by
        have := hf x.val x.property
        simp only [Side.level] at this
        change -(n:ℤ) ≤ 2 * x.val 0
        omega
    refine h.trans_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
    congr 2
    ext k
    fin_cases k <;> simp [axisReflection,Side.meet,Side.normal]
    ring
  · have h := layer_form_nonneg hr.stationary A (hr.diagonal 0 1 (by decide) 1 (.inl rfl) (-(n:ℤ)))
      (fun x : ↥f.support => x.val) (fun x => f x) fun x => by
        have := hf x.val x.property
        simp only [Side.level] at this
        change -(n:ℤ) ≤ x.val 0 + 1 * x.val 1
        omega
    refine h.trans_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
    congr 2
    ext k
    fin_cases k <;> simp [diagonalReflection,Side.meet,Side.normal] <;> ring

/-- The covariance of any one-site observable. -/
theorem base_corr (hr : IsReflectionPositiveState ν.toMeasure) (A : C(Spin N,ℝ)) :
    Base 0 (corr ν A) where
  cubic := corr_cubic hr A
  positive := corr_positive hr A
  bounded := by
    refine ⟨‖A‖*‖A‖,fun x => ?_⟩
    have hb (σ : SpinConfiguration N) : ‖A (σ 0) * A (σ x)‖ ≤ ‖A‖*‖A‖ := by
      rw [norm_mul]
      exact mul_le_mul (A.norm_coe_le_norm _) (A.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
    have h0 := norm_integral_le_of_norm_le_const (μ := ν.toMeasure) (.of_forall hb)
    rwa [probReal_univ,mul_one] at h0

theorem charge_corr (h : Threshold.BoundaryState β ν) (i j : Fin N) (x : Site) :
    charge i j 1 ν x = 2 * corr ν (spinCoordinate N i) x := by
  obtain ⟨hr,hs,_⟩ := Current.signed h
  rw [Current.charge_one h]
  have h0 := hs.coordinate_pair hr.stationary i 0 x
  rw [sub_zero] at h0
  change _ = 2 * ∫ σ, (σ 0).val i * (σ x).val i ∂ν.toMeasure
  rw [h0]
  ring

theorem Base.scale {m : ℕ} {K : Site → ℝ} (h : Base m K) {a : ℝ} (ha : 0 ≤ a) :
    Base m fun x => a * K x where
  cubic := ⟨fun i x => congrArg _ (h.cubic.flip i x),fun e x => congrArg _ (h.cubic.perm e x)⟩
  positive v f hf n := by
    have h0 := mul_nonneg ha (h.positive v f hf n)
    refine h0.trans_eq ?_
    rw [form_apply,form_apply,Finsupp.mul_sum]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [Finsupp.mul_sum]
    exact Finsupp.sum_congr fun y _ => by ring
  bounded := by
    obtain ⟨C,hC⟩ := h.bounded
    exact ⟨a*C,fun x => by rw [abs_mul,abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left (hC x) ha⟩

theorem base (h : Threshold.BoundaryState β ν) (i j : Fin N) : Base 0 (charge i j 1 ν) := by
  rw [funext (charge_corr h i j)]
  exact (base_corr (Current.signed h).1 _).scale two_pos.le

theorem infrared (h : Threshold.BoundaryState β ν) (i j : Fin N) {t : ℕ} (ht : 1 ≤ t) :
    charge i j 1 ν (axis t) ≤ 750 / (N:ℝ) / t := by
  have hN : (0:ℝ) < N := by exact_mod_cast N.pos
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  rw [Current.charge_one h]
  have h0 := (h.point (axis t)).2
  have hd : dist (axis t) 0 = t := by
    rw [dist_zero_right,axis,Pi.norm_single,Int.norm_natCast]
  rw [hd] at h0
  calc _ ≤ 2 / (N:ℝ) * (375 / t) := by
        refine mul_le_mul_of_nonneg_left (h0.trans ?_) (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) ht0 (by linarith)
    _ = _ := by field_simp; norm_num

/-- Summable/laplacian.md: the inserted two-point function decays with degree five. -/
theorem energy_bound (h : Threshold.BoundaryState β ν) (i j : Fin N) :
    ∃ A, ∀ t : ℕ, 2 ≤ t → lap (lap (charge i j 1 ν)) (axis t) ≤ A / (t:ℝ)^5 :=
  (base h i j).inserted_bound fun _ => infrared h i j

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
