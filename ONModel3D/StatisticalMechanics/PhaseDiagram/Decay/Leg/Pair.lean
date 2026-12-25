module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Result

/-! One double label and two ordinary ones at arbitrary distances,
twoplane/average.md (3). An auxiliary label at the selected distance replaces the
amplitude there by the smoothed amplitude at the distance of the nearer label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open MeasureTheory
open Growth hiding Exchange
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

theorem triple_ordered (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x u v : Site, 1 ≤ radius (u - x) → radius (u - x) ≤ radius (v - x) →
      triple i j ν x u v ≤ C * envelope i j ν ρ (radius (u - x)) *
        √(axial i j ν (radius (u - x)) * axial i j ν (radius (v - x))) := by
  have p := profile h hij
  have q := reflected_estimate h hij
  have e := Product.exchange hij h
  obtain ⟨c,-,hs⟩ := select p q hρ (le_refl (2 * ρ))
  obtain ⟨M,A,hM,-,hA,hs⟩ := hs 0 0
  obtain ⟨K,hK⟩ := q.chain c
  let d₀ := 64 * M
  have hb₁ := p.double_pos 1
  let C := 4 * ((d₀:ℝ) ^ ρ / double i j ν 1) + 4 * |K| * (128:ℝ) ^ ρ * A
  have hC : 0 < C := by positivity
  refine ⟨C,hC,fun x u v hu huv => ?_⟩
  have hgu : charge i j 1 ν (u - x) ≤ axial i j ν (radius (u - x)) := p.axis_le _
  have hgv : charge i j 1 ν (v - x) ≤ axial i j ν (radius (v - x)) := p.axis_le _
  have ha : axial i j ν (radius (v - x)) ≤ axial i j ν (radius (u - x)) := p.anti huv
  have hgs := p.pos (radius (u - x))
  have hgt := p.pos (radius (v - x))
  have hB := p.envelope_pos (ρ := ρ) hu
  have hrs : √(axial i j ν (radius (v - x))) ≤ √(axial i j ν (radius (u - x))) :=
    Real.sqrt_le_sqrt ha
  have hcu := p.charge_nonneg (u - x)
  have hcv := p.charge_nonneg (v - x)
  rw [Real.sqrt_mul hgs.le]
  by_cases hd : d₀ ≤ radius (u - x)
  swap
  · have h₁ : 1 ≤ (d₀:ℝ) ^ ρ / double i j ν 1 * envelope i j ν ρ (radius (u - x)) := by
      rw [div_mul_eq_mul_div,one_le_div hb₁]
      refine (Profile.envelope_floor hu).trans (mul_le_mul_of_nonneg_right ?_ hB.le)
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega)) hρ
    have root (r : ℕ) : axial i j ν r ≤ √(axial i j ν r) := by
      apply Real.le_sqrt_of_sq_le
      exact pow_le_of_le_one (p.pos r).le (p.le_one r) two_ne_zero
    calc triple i j ν x u v
        ≤ 4 * (charge i j 1 ν (u - x) * charge i j 1 ν (v - x)) := e.triple_le p x u v
      _ ≤ 4 * (1 * (√(axial i j ν (radius (u - x))) * √(axial i j ν (radius (v - x))))) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hgu.trans (root _)) (hgv.trans (root _))
            hcv (Real.sqrt_nonneg _)) (by norm_num)
      _ ≤ 4 * (((d₀:ℝ) ^ ρ / double i j ν 1 * envelope i j ν ρ (radius (u - x))) *
            (√(axial i j ν (radius (u - x))) * √(axial i j ν (radius (v - x))))) := by gcongr
      _ = 4 * ((d₀:ℝ) ^ ρ / double i j ν 1) * envelope i j ν ρ (radius (u - x)) *
            (√(axial i j ν (radius (u - x))) * √(axial i j ν (radius (v - x)))) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB.le) (by positivity)
          exact le_add_of_nonneg_right (by positivity)
  obtain ⟨r,hr,-,-⟩ := hs _ hd
  have hlow := hr.low
  have hhigh := hr.high
  have hy : radius (x + axis r - x) = r := by rw [add_sub_cancel_left,radius_axis]
  have hgy : charge i j 1 ν (x + axis r - x) = axial i j ν r := by
    rw [add_sub_cancel_left,axial]
  have hgr := p.pos r
  have ht := e.triangle p x u v (x + axis r)
  rw [hgy] at ht
  have hq : axial i j ν (r / 16) ≤ c * axial i j ν r :=
    (p.anti (Nat.div_le_div_left (by norm_num) (by norm_num))).trans hr.ratio
  have h₁ := hK r hlow hq x u (x + axis r) (by omega) hy.ge
  have h₂ := hK r hlow hq x v (x + axis r) (by omega) hy.ge
  rw [hy,Real.sqrt_mul hgs.le] at h₁
  rw [hy,Real.sqrt_mul hgt.le] at h₂
  have hz : (0:ℝ) < (r / 64 : ℕ) := by exact_mod_cast (by omega : 0 < r / 64)
  have hdb : double i j ν (r / 64) ≤ (128:ℝ) ^ ρ * envelope i j ν ρ r := by
    refine (double_le_scale (ρ := ρ) (by omega) (Nat.div_le_self _ _)).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ hρ)
        (p.envelope_pos (by omega)).le)
    rw [div_le_iff₀ hz]
    exact_mod_cast (by omega : r ≤ 128 * (r / 64))
  have hpay : envelope i j ν ρ r * √(axial i j ν (radius (u - x))) ≤
      A * envelope i j ν ρ (radius (u - x)) * √(axial i j ν r) := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (p.anti (Nat.div_le_self _ 4)))
      (p.envelope_pos (by omega)).le) hr.pay
  have sq {t : ℕ} : √(axial i j ν t) * √(axial i j ν t) = axial i j ν t :=
    Real.mul_self_sqrt (p.pos t).le
  have hEr := (p.envelope_pos (ρ := ρ) (by omega : 1 ≤ r)).le
  have hdn := (p.double_pos (r / 64)).le
  rw [← sq (t := radius (u - x))] at hgu
  rw [← sq (t := radius (v - x))] at hgv
  rw [← sq (t := r)] at ht
  have sa := Real.sqrt_nonneg (axial i j ν (radius (u - x)))
  have sb := Real.sqrt_nonneg (axial i j ν (radius (v - x)))
  have sr := Real.sqrt_pos.mpr hgr
  generalize √(axial i j ν (radius (u - x))) = a at *
  generalize √(axial i j ν (radius (v - x))) = b at *
  generalize √(axial i j ν r) = g at *
  generalize envelope i j ν ρ (radius (u - x)) = E at *
  generalize envelope i j ν ρ r = F at *
  generalize double i j ν (r / 64) = D at *
  have hk₁ : triple i j ν x u (x + axis r) ≤ |K| * ((128:ℝ) ^ ρ * F) * (a * g) :=
    h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self K) hdb hdn (abs_nonneg K))
      (by positivity))
  have hk₂ : triple i j ν x v (x + axis r) ≤ |K| * ((128:ℝ) ^ ρ * F) * (b * g) :=
    h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self K) hdb hdn (abs_nonneg K))
      (by positivity))
  have hsum : g * g * triple i j ν x u v ≤
      g * g * (4 * |K| * (128:ℝ) ^ ρ * A * E * (a * b)) := by
    refine ht.trans ?_
    calc _ ≤ 2 * (b * b * (|K| * ((128:ℝ) ^ ρ * F) * (a * g))) +
          2 * (a * a * (|K| * ((128:ℝ) ^ ρ * F) * (b * g))) := by
          have t₁ := p.triple_nonneg x u (x + axis r)
          have t₂ := p.triple_nonneg x v (x + axis r)
          gcongr
      _ = 2 * |K| * (128:ℝ) ^ ρ * (a * b) * g * (F * b + F * a) := by ring
      _ ≤ 2 * |K| * (128:ℝ) ^ ρ * (a * b) * g * (A * E * g + A * E * g) := by
          have : F * b ≤ A * E * g := (mul_le_mul_of_nonneg_left hrs hEr).trans hpay
          gcongr
      _ = _ := by ring
  refine (le_of_mul_le_mul_left hsum (by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB.le) (by positivity)
  exact le_add_of_nonneg_left (by positivity)

/-- The bound without an order of the two distances. -/
theorem triple_pair (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x u v : Site, 1 ≤ radius (u - x) → 1 ≤ radius (v - x) →
      triple i j ν x u v ≤ C * envelope i j ν ρ (min (radius (u - x)) (radius (v - x))) *
        (√(axial i j ν (radius (u - x))) * √(axial i j ν (radius (v - x)))) := by
  have p := profile h hij
  obtain ⟨C,hC,hc⟩ := triple_ordered h hij hρ
  refine ⟨C,hC,fun x u v hu hv => ?_⟩
  rcases le_total (radius (u - x)) (radius (v - x)) with hl | hl
  · rw [min_eq_left hl,← Real.sqrt_mul (p.pos _).le]
    exact hc x u v hu hl
  · rw [min_eq_right hl,mul_comm √(axial i j ν (radius (u - x))),← Real.sqrt_mul (p.pos _).le,
      triple_comm]
    exact hc x v u hv hl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
