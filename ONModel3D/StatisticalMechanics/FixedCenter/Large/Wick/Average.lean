module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Path
import Mathlib.Tactic

/-! Integration of one amplitude under the sign average,
uniform-phase-diagram/center/sign.md, lines 36–42. A factor of the coordinate
`i` is the starting leg of a path. The two-point and four-point readings solve
the integral equation of the open paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Function MeasureTheory Set
open scoped Topology

variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem continuous_signed (s : V → ℤˣ) : Continuous (signed s) :=
  continuous_pi fun x => continuous_const.mul (continuous_apply x)

theorem continuous_energy (J : V → V → ℝ) : Continuous (energy J) := by
  unfold energy
  fun_prop

variable [DecidableEq V] {J : V → V → ℝ}

theorem continuous_average {f : (V → ℝ) → ℝ} (hf : Continuous f) : Continuous (average J f) :=
  (continuous_finsetSum _ fun s _ => (hf.comp (continuous_signed s)).mul
    (Real.continuous_exp.comp ((continuous_energy J).comp (continuous_signed s)))).div_const _

theorem continuous_partition : Continuous (partition J) := continuous_average continuous_const

theorem continuous_pair (i j : V) : Continuous (pair J i j) :=
  continuous_average ((continuous_apply i).mul (continuous_apply j))

theorem partition_pos (r : V → ℝ) : 0 < partition J r := by
  refine div_pos (Finset.sum_pos (fun s _ => ?_) Finset.univ_nonempty) (by positivity)
  rw [one_mul]
  exact Real.exp_pos _

theorem average_add {f g : (V → ℝ) → ℝ} (r : V → ℝ) :
    average J (fun ξ => f ξ + g ξ) r = average J f r + average J g r := by
  simp only [average, add_mul, Finset.sum_add_distrib, add_div]

theorem average_const_mul (c : ℝ) (f : (V → ℝ) → ℝ) (r : V → ℝ) :
    average J (fun ξ => c * f ξ) r = c * average J f r := by
  simp only [average, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

theorem average_sum {ι : Type*} (s : Finset ι) (f : ι → (V → ℝ) → ℝ) (r : V → ℝ) :
    average J (fun ξ => ∑ k ∈ s, f k ξ) r = ∑ k ∈ s, average J (f k) r := by
  simp only [average, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]

omit [Fintype V] in
theorem signed_update (s : V → ℤˣ) (r : V → ℝ) (i : V) (t : ℝ) :
    signed s (update r i t) = update (signed s r) i (((s i : ℤ) : ℝ) * t) := by
  funext x
  by_cases h : x = i
  · subst h
    simp [signed]
  · simp [signed, h]

omit [Fintype V] in
theorem hasDerivAt_update_apply (ξ : V → ℝ) (i x : V) (t : ℝ) :
    HasDerivAt (fun t => update ξ i t x) (if x = i then 1 else 0) t := by
  by_cases h : x = i
  · subst h
    simpa using hasDerivAt_id' t
  · simpa [h] using hasDerivAt_const t (ξ x)

theorem hasDerivAt_energy (hJ : ∀ x y, J x y = J y x) (ξ : V → ℝ) (i : V) (t : ℝ) :
    HasDerivAt (fun t => energy J (update ξ i t)) (∑ y, J i y * update ξ i t y) t := by
  have h1 : HasDerivAt (fun t => ∑ x, ∑ y, J x y * (update ξ i t x * update ξ i t y))
      (∑ x, ∑ y, J x y * ((if x = i then 1 else 0) * update ξ i t y +
        update ξ i t x * (if y = i then 1 else 0))) t :=
    HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ =>
      ((hasDerivAt_update_apply ξ i x t).mul (hasDerivAt_update_apply ξ i y t)).const_mul _
  refine (h1.div_const 2).congr_deriv ?_
  simp only [mul_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  have e1 : ∑ x, ∑ y, (if x = i then J x y * update ξ i t y else 0) =
      ∑ y, J i y * update ξ i t y := by
    rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have e2 : ∑ x, ∑ y, (if y = i then J x y * update ξ i t x else 0) =
      ∑ y, J i y * update ξ i t y := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun x _ => by rw [hJ x i]
  rw [e1, e2]
  ring

omit [Fintype V] [DecidableEq V] in
theorem sq_sign (s : V → ℤˣ) (i : V) : ((s i : ℤ) : ℝ) * ((s i : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]

/-- A leg at `i` starts by integrating the amplitude at `i`. -/
theorem average_leg (hJ : ∀ x y, J x y = J y x) {f f' : (V → ℝ) → ℝ} (hf : Continuous f)
    (hf' : Continuous f') (i : V)
    (hd : ∀ ξ : V → ℝ, HasDerivAt (fun t => f (update ξ i t)) (f' ξ) (ξ i)) :
    average J (fun ξ => ξ i * f ξ) =
      sweep i (average J fun ξ => f' ξ + f ξ * ∑ y, J i y * ξ y) := by
  funext r
  let A (t : ℝ) := (∑ s : V → ℤˣ, ((s i : ℤ) : ℝ) * (f (signed s (update r i t)) *
    Real.exp (energy J (signed s (update r i t))))) / 2 ^ Fintype.card V
  have hA (t : ℝ) : HasDerivAt A (average J (fun ξ => f' ξ + f ξ * ∑ y, J i y * ξ y)
      (update r i t)) t := by
    have h1 (s : V → ℤˣ) : HasDerivAt (fun t => ((s i : ℤ) : ℝ) * (f (signed s (update r i t)) *
        Real.exp (energy J (signed s (update r i t)))))
        ((f' (signed s (update r i t)) + f (signed s (update r i t)) *
          ∑ y, J i y * signed s (update r i t) y) *
            Real.exp (energy J (signed s (update r i t)))) t := by
      let ε : ℝ := ((s i : ℤ) : ℝ)
      let ξ := signed s (update r i t)
      have hξ : ξ i = ε * t := by simp [ξ, signed, ε]
      have hu (t' : ℝ) : signed s (update r i t') = update ξ i (ε * t') := by
        rw [signed_update]
        simp only [ξ, signed_update, update_idem, ε]
      have hl : HasDerivAt (fun t' : ℝ => ε * t') ε t := by
        simpa using (hasDerivAt_id' t).const_mul ε
      have h2 : HasDerivAt (fun t' => f (update ξ i (ε * t'))) (f' ξ * ε) t := by
        have := hd ξ
        rw [hξ] at this
        exact this.comp t hl
      have h3 : HasDerivAt (fun t' => energy J (update ξ i (ε * t')))
          ((∑ y, J i y * ξ y) * ε) t := by
        have := hasDerivAt_energy hJ ξ i (ε * t)
        have hs : update ξ i (ε * t) = ξ := by rw [← hξ, update_eq_self]
        rw [hs] at this
        exact this.comp t hl
      have h4 := (h2.mul h3.exp).const_mul ε
      have hs : update ξ i (ε * t) = ξ := by rw [← hξ, update_eq_self]
      simp only [← hu] at h4
      refine h4.congr_deriv ?_
      change ε * (f' ξ * ε * Real.exp (energy J ξ) +
        f ξ * (Real.exp (energy J ξ) * ((∑ y, J i y * ξ y) * ε))) = _
      have hε : ε * ε = 1 := sq_sign s i
      calc _ = ε * ε * ((f' ξ + f ξ * ∑ y, J i y * ξ y) * Real.exp (energy J ξ)) := by ring
        _ = _ := by rw [hε, one_mul]
    exact (HasDerivAt.fun_sum fun s _ => h1 s).div_const _
  have hc : Continuous (average J fun ξ => f' ξ + f ξ * ∑ y, J i y * ξ y) :=
    continuous_average (hf'.add (hf.mul (continuous_finsetSum _ fun y _ =>
      continuous_const.mul (continuous_apply y))))
  have h0 : A 0 = 0 := by
    let e := Equiv.mulLeft (Pi.mulSingle i (-1 : ℤˣ) : V → ℤˣ)
    have hs (s : V → ℤˣ) : signed (e s) (update r i 0) = signed s (update r i 0) := by
      funext x
      by_cases h : x = i
      · subst h
        simp [signed]
      · simp [signed, e, h]
    have hsum := Equiv.sum_comp e fun s : V → ℤˣ => ((s i : ℤ) : ℝ) *
      (f (signed s (update r i 0)) * Real.exp (energy J (signed s (update r i 0))))
    simp only [hs] at hsum
    have hi (s : V → ℤˣ) : (((e s) i : ℤ) : ℝ) = -((s i : ℤ) : ℝ) := by simp [e]
    simp only [hi, neg_mul, Finset.sum_neg_distrib] at hsum
    change _ / _ = _
    rw [show (∑ s : V → ℤˣ, ((s i : ℤ) : ℝ) * (f (signed s (update r i 0)) *
      Real.exp (energy J (signed s (update r i 0))))) = 0 by linarith only [hsum], zero_div]
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r i)
    (fun t _ => hA t) ((hc.comp (continuous_line i r)).intervalIntegrable _ _)
  rw [sweep, hI, h0, sub_zero]
  simp only [A, average, update_eq_self]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [signed]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
