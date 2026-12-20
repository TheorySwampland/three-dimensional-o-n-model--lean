module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeMerge
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeTransfer

/-! A fixed assignment of two signs uses only cross terms between
opposite signs in the exponent. Both orders of each such pair occur
in the common off-diagonal majorant of os/angular.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Charge (coord source axisSum continuous_axisSum)
open scoped ComplexOrder ComplexConjugate

variable {N : ℕ+} {T I : Type} {i j : Fin N}

theorem cross_le_offDiagonal [Fintype I] [DecidableEq I] (S : Finset I)
    {K : I → I → ℝ} (hK : ∀ a b, 0 ≤ K a b) (hs : ∀ a b, K a b = K b a)
    {d : I → ℝ} (hd : ∀ a, 0 ≤ d a) :
    2 * (∑ a ∈ S, ∑ b ∈ Sᶜ, d a * d b * K a b) ≤ offDiagonal d K := by
  let w (a b) := d a * d b * K a b
  have hp (a b) : 0 ≤ w a b := mul_nonneg (mul_nonneg (hd a) (hd b)) (hK a b)
  have he : ∑ a ∈ S, ∑ b ∈ Sᶜ, w a b = ∑ b ∈ Sᶜ, ∑ a ∈ S, w b a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    unfold w
    rw [hs a b,mul_comm (d a)]
  change 2 * (∑ a ∈ S, ∑ b ∈ Sᶜ, w a b) ≤ ∑ a, ∑ b ∈ Finset.univ.erase a, w a b
  rw [two_mul,← Finset.sum_add_sum_compl S]
  refine add_le_add (Finset.sum_le_sum fun a ha => ?_) (he.le.trans
    (Finset.sum_le_sum fun b hb => ?_))
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => hp a b
    intro b hb
    exact Finset.mem_erase.mpr ⟨fun h => Finset.mem_compl.mp hb (h.symm ▸ ha),Finset.mem_univ b⟩
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => hp b a
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun h => Finset.mem_compl.mp hb (h ▸ ha),Finset.mem_univ a⟩

def collectSource (S : Finset I) (C : I → T → ℝ) (d : I → ℝ) (x : T) : ℝ :=
  ∑ a ∈ S, d a * C a x

theorem collectSource_nonneg (S : Finset I) {C : I → T → ℝ} (hC : ∀ a, 0 ≤ C a)
    {d : I → ℝ} (hd : ∀ a, 0 ≤ d a) : 0 ≤ collectSource S C d :=
  fun x => Finset.sum_nonneg fun a _ => mul_nonneg (hd a) (hC a x)

variable [Fintype T]

theorem axisSum_collect (i : Fin N) (S : Finset I) (C : I → T → ℝ) (d : I → ℝ)
    (η : T → Spin N) :
    axisSum i (collectSource S C d) η = ∑ a ∈ S, d a * axisSum i (C a) η := by
  simp only [axisSum,collectSource,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem source_collect (i j : Fin N) (S : Finset I) (C : I → T → ℝ) (d : I → ℝ)
    (η : T → Spin N) :
    source i j (collectSource S C d) η = ∑ a ∈ S, (d a:ℂ) * source i j (C a) η := by
  simp only [source,collectSource,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem axisSum_collect_pair (ρ : ProbabilityMeasure (T → Spin N)) (i : Fin N)
    (S U : Finset I) (C : I → T → ℝ) (d : I → ℝ) :
    (∫ η, axisSum i (collectSource S C d) η * axisSum i (collectSource U C d) η ∂ρ.toMeasure) =
      ∑ a ∈ S, ∑ b ∈ U, d a * d b *
        ∫ η, axisSum i (C a) η * axisSum i (C b) η ∂ρ.toMeasure := by
  let H (a b : I) (η : T → Spin N) := d a * d b * (axisSum i (C a) η * axisSum i (C b) η)
  have hi (a b) : Integrable (H a b) ρ.toMeasure :=
    (((continuous_axisSum i (C a)).mul (continuous_axisSum i (C b))).const_mul _
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (η : T → Spin N) :
      axisSum i (collectSource S C d) η * axisSum i (collectSource U C d) η =
        ∑ a ∈ S, ∑ b ∈ U, H a b η := by
    rw [axisSum_collect,axisSum_collect,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      mul_mul_mul_comm _ _ _ _
  simp only [he]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hi a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  simp only [H,integral_const_mul]

def signedSource (i j : Fin N) (p : T → ℝ) (b : Bool) (η : T → Spin N) : ℂ :=
  if b then source i j p η else conj (source i j p η)

theorem signedSource_series (h : i ≠ j) {p : T → ℝ} (hp : 0 ≤ p) (b : Bool) :
    Series h (signedSource i j p b) := by
  unfold signedSource
  cases b
  · simp only [Bool.false_eq_true,ite_false,source,map_sum,map_mul,
      Complex.conj_ofReal]
    exact Series.sum _ (fun x η => (p x:ℂ) * conj (coord i j (η x)))
      (fun x _ => (Term.positive h x).conjugate.series.scale (hp x))
  · simp only [ite_true,source]
    exact Series.sum _ (fun x η => (p x:ℂ) * coord i j (η x))
      (fun x _ => (Term.positive h x).series.scale (hp x))

theorem signedSource_sum [Fintype I] [DecidableEq I] (i j : Fin N)
    (C : I → T → ℝ) (d : I → ℝ) (b : I → Bool) (η : T → Spin N) :
    let S := Finset.univ.filter fun a => b a = true
    (∑ a, (d a:ℂ) * signedSource i j (C a) (b a) η) =
      source i j (collectSource S C d) η + conj (source i j (collectSource Sᶜ C d) η) := by
  intro S
  rw [source_collect,source_collect,map_sum,← Finset.sum_add_sum_compl S]
  refine congrArg₂ (·+·) (Finset.sum_congr rfl fun a ha => ?_)
    (Finset.sum_congr rfl fun a ha => ?_)
  · rw [signedSource,ite_eq_left (Finset.mem_filter.mp ha).2]
  · have hh : b a ≠ true := fun hb => (Finset.mem_compl.mp ha)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
    rw [signedSource,ite_eq_right hh,map_mul,Complex.conj_ofReal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge
end
