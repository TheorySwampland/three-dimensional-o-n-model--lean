module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeEnergy

/-! The product of real linear readings is a finite sum over the
independent site and charge choices for each slot. Replacing each
coefficient by a majorant works whenever all the integrated monomials
are nonnegative real numbers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Charge (coord axisSum)
open scoped ComplexOrder ComplexConjugate

variable {Ω I D : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
  [OpensMeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype D]

theorem integral_expansion (ρ : ProbabilityMeasure Ω) (P : I → D → Ω → ℂ)
    (hP : ∀ a b, Continuous (P a b)) (c : I → D → ℂ) (X : I → Ω → ℝ)
    (hx : ∀ a η, (X a η : ℂ) = ∑ b, c a b * P a b η) :
    (↑(∫ η, ∏ a, X a η ∂ρ.toMeasure) : ℂ) =
      ∑ u : I → D, (∏ a, c a (u a)) * ∫ η, ∏ a, P a (u a) η ∂ρ.toMeasure := by
  have hi (u : I → D) : Integrable (fun η => (∏ a, c a (u a)) * ∏ a, P a (u a) η)
      ρ.toMeasure :=
    ((continuous_finsetProd _ fun a _ => hP a (u a)).const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_prod,hx,Fintype.prod_sum,Finset.prod_mul_distrib]
  rw [integral_finsetSum _ (fun u _ => hi u)]
  simp only [integral_const_mul]

theorem integral_majorant (ρ : ProbabilityMeasure Ω) (P : I → D → Ω → ℂ)
    (hP : ∀ a b, Continuous (P a b))
    (hp : ∀ u : I → D, 0 ≤ ∫ η, ∏ a, P a (u a) η ∂ρ.toMeasure)
    (c : I → D → ℂ) (C : I → D → ℝ) (hc : ∀ a b, ‖c a b‖ ≤ C a b)
    (X Y : I → Ω → ℝ) (hx : ∀ a η, (X a η : ℂ) = ∑ b, c a b * P a b η)
    (hy : ∀ a η, (Y a η : ℂ) = ∑ b, (C a b : ℂ) * P a b η) :
    |∫ η, ∏ a, X a η ∂ρ.toMeasure| ≤ ∫ η, ∏ a, Y a η ∂ρ.toMeasure := by
  have hu := integral_expansion ρ P hP c X hx
  have hv := integral_expansion ρ P hP (fun a b => ↑(C a b)) Y hy
  rw [← Real.norm_eq_abs,← Complex.norm_real,hu,← Complex.ofReal_re (∫ η, ∏ a, Y a η ∂ρ.toMeasure),
    hv,Complex.re_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [norm_mul,Complex.norm_prod,← Complex.ofReal_prod,Complex.re_ofReal_mul,
    Complex.re_eq_norm.mpr (hp u)]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => hc a (u a))) (norm_nonneg _)

variable {N : ℕ+} {T : Type} [Fintype T] {i j : Fin N}

def leg (i j k : Fin N) (b : Bool) (s : Spin N) : ℂ :=
  if k = i ∨ k = j then (if b then coord i j s else conj (coord i j s))
  else (s.val k : ℂ)

def phase (j k : Fin N) (b : Bool) : ℂ :=
  if k = j then (if b then -Complex.I else Complex.I) else 1

theorem norm_phase (j k : Fin N) (b : Bool) : ‖phase j k b‖ = 1 := by
  unfold phase
  split_ifs <;> simp

omit [Fintype T] in
theorem leg_term (h : i ≠ j) (k : Fin N) (b : Bool) (x : T) :
    Term h (fun η => leg i j k b (η x)) := by
  by_cases he : k = i ∨ k = j
  · cases b
    · simpa only [leg,ite_eq_left he,Bool.false_eq_true,ite_false] using
        (Term.positive h x).conjugate
    · simpa only [leg,ite_eq_left he,ite_true] using Term.positive h x
  · simpa only [leg,ite_eq_right he] using
      Term.other h x (not_or.mp he).1 (not_or.mp he).2

theorem leg_sum (i j k : Fin N) (s : Spin N) :
    ∑ b, leg i j k b s = (↑(2 * s.val (if k = j then i else k)) : ℂ) := by
  rw [Fintype.sum_bool]
  by_cases h : k = j
  · simp [leg,h,coord]
    ring
  by_cases h' : k = i
  · simp only [leg,h',true_or,ite_true,ite_false,Bool.false_eq_true]
    simp [coord]
    ring
  · simp [leg,h,h',two_mul]

theorem phase_leg_sum (i j k : Fin N) (s : Spin N) :
    ∑ b, phase j k b * leg i j k b s = (↑(2 * s.val k) : ℂ) := by
  by_cases h : k = j
  · rw [Fintype.sum_bool]
    apply Complex.ext <;> simp [leg,phase,h,coord,Complex.mul_re,Complex.mul_im]
    ring
  · simpa only [phase,ite_eq_right h,one_mul] using leg_sum i j k s

theorem axis_expansion (i j k : Fin N) (p : T → ℝ) (η : T → Spin N) :
    (axisSum k p η : ℂ) = ∑ u : T × Bool,
      (↑(p u.1 / 2) : ℂ) * phase j k u.2 * leg i j k u.2 (η u.1) := by
  rw [Fintype.sum_prod_type,axisSum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mul_assoc,← Finset.mul_sum,phase_leg_sum,← Complex.ofReal_mul]
  congr 1
  ring

theorem axis_merged (i j k : Fin N) (p : T → ℝ) (η : T → Spin N) :
    (axisSum (if k = j then i else k) p η : ℂ) = ∑ u : T × Bool,
      (↑(p u.1 / 2) : ℂ) * leg i j k u.2 (η u.1) := by
  rw [Fintype.sum_prod_type,axisSum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [← Finset.mul_sum,leg_sum,← Complex.ofReal_mul]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularCharge
end
