module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Transverse
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Causal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Definition

/-! The polynomials of positive/orbit.md (2) in the source of the outer window: one or
two labels at the site `x` in the plane of the first and a third colour, against fixed
positive labels. The middle coefficient of two labels is the second moment without trace,
that is the mean time of an arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open Product Graph.Source
open Decay.Graph (mass)
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {N : ℕ+} {i j m : Fin N}
  {u v : E → I} {J : E → ℝ} {P M : Multiset (I → ℝ)} {W : I → ℝ} {x : I} {k : ℕ}

/-- The unit window at a site. -/
abbrev spot (x : I) : I → ℝ := Pi.single x 1

theorem value_spot (x : I) (σ : I → Spin N) : value i j (spot x) σ = coord i j (σ x) := by
  rw [value, Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun y _ hy => by
    rw [spot, Pi.single_eq_of_ne hy, Complex.ofReal_zero, zero_mul]]
  simp

/-- One end at `x`, the others in `W`. -/
def near (u v : E → I) (J : E → ℝ) (i j : Fin N) (P : Multiset (I → ℝ)) (W : I → ℝ) (x : I) : ℝ :=
  table u v J i j P (spot x ::ₘ Multiset.replicate (P.card - 1) W) / (P.card - 1).factorial

/-- Two ends at `x`, the others in `W`. -/
def both (u v : E → I) (J : E → ℝ) (i j : Fin N) (P : Multiset (I → ℝ)) (W : I → ℝ) (x : I) : ℝ :=
  table u v J i j P (spot x ::ₘ spot x ::ₘ Multiset.replicate (P.card - 2) W) /
    (P.card - 2).factorial

/-- The total time at `x`, up to the factor of one arm. -/
def time (u v : E → I) (J : E → ℝ) (i j m : Fin N) (P : Multiset (I → ℝ)) (W : I → ℝ) (x : I) : ℝ :=
  spare u v J i j m P (Multiset.replicate P.card W) x / P.card.factorial

theorem coord_third (i j m : Fin N) (s : Spin N) : coord i m s =
    1 / 2 * coord i j s + 1 / 2 * conj (coord i j s) + Complex.I * (s.val m : ℂ) := by
  simp only [coord, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

omit [Fintype I] [DecidableEq I] in
theorem coord_third_sq (i j m : Fin N) (x : I) (σ : I → Spin N) : coord i m (σ x) ^ 2 =
    1 / 4 * coord i j (σ x) ^ 2 + 1 / 4 * conj (coord i j (σ x)) ^ 2 + (bulk i j m x σ : ℂ) +
      Complex.I * (coord i j (σ x) * ((σ x).val m : ℂ)) +
        Complex.I * (conj (coord i j (σ x)) * ((σ x).val m : ℂ)) := by
  have h : (bulk i j m x σ : ℂ) = coord i j (σ x) * conj (coord i j (σ x)) / 2 -
      ((σ x).val m : ℂ) ^ 2 := by
    rw [Complex.mul_conj', bulk]
    push_cast
    ring
  rw [h, coord_third i j m]
  linear_combination ((σ x).val m : ℂ) ^ 2 * Complex.I_sq

omit [DecidableEq I] in
theorem labels_left (f : I → ℝ) (P M : Multiset (I → ℝ)) (σ : I → Spin N) :
    labels i j (f ::ₘ P) M σ = value i j f σ * labels i j P M σ := by
  simp only [labels, Multiset.map_cons, Multiset.prod_cons, mul_assoc]

omit [DecidableEq I] in
theorem labels_right (f : I → ℝ) (P M : Multiset (I → ℝ)) (σ : I → Spin N) :
    labels i j P (f ::ₘ M) σ = conj (value i j f σ) * labels i j P M σ := by
  simp only [labels, Multiset.map_cons, Multiset.prod_cons, mul_left_comm]

omit [DecidableEq I] in
theorem labels_power (P : Multiset (I → ℝ)) (W : I → ℝ) (n : ℕ) (σ : I → Spin N) :
    labels i j P 0 σ * conj (value i j W σ) ^ n = labels i j P (Multiset.replicate n W) σ := by
  simp [labels]

omit [DecidableEq I] in
theorem continuous_labels_third (P M : Multiset (I → ℝ)) (x : I) :
    Continuous fun σ : I → Spin N => labels i j P M σ * ((σ x).val m : ℂ) :=
  (continuous_labels i j P M).mul (Complex.continuous_ofReal.comp (continuous_third m x))

omit [DecidableEq I] in
theorem average_three {A B C : (I → Spin N) → ℂ} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) : average u v J (fun σ => A σ + B σ + C σ) =
      average u v J A + average u v J B + average u v J C := by
  rw [average_add (F := fun σ => A σ + B σ) (hA.add hB) hC, average_add hA hB]

/-- One label in the third plane. -/
theorem average_one (hij : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) (P M : Multiset (I → ℝ)) (x : I) :
    average u v J (fun σ => labels i j P M σ * coord i m (σ x)) =
      ((table u v J i j (spot x ::ₘ P) M + table u v J i j P (spot x ::ₘ M)) / 2 : ℝ) := by
  have he (σ : I → Spin N) : labels i j P M σ * coord i m (σ x) =
      1 / 2 * labels i j (spot x ::ₘ P) M σ + 1 / 2 * labels i j P (spot x ::ₘ M) σ +
        Complex.I * (labels i j P M σ * ((σ x).val m : ℂ)) := by
    rw [labels_left, labels_right, value_spot, coord_third i j m]
    ring
  have c1 : Continuous fun σ : I → Spin N => 1 / 2 * labels i j (spot x ::ₘ P) M σ :=
    continuous_const.mul (continuous_labels i j _ _)
  have c2 : Continuous fun σ : I → Spin N => 1 / 2 * labels i j P (spot x ::ₘ M) σ :=
    continuous_const.mul (continuous_labels i j _ _)
  have c3 : Continuous fun σ : I → Spin N =>
      Complex.I * (labels i j P M σ * ((σ x).val m : ℂ)) :=
    continuous_const.mul (continuous_labels_third P M x)
  simp only [he]
  rw [average_three c1 c2 c3, average_const_mul, average_const_mul, average_const_mul,
    average_labels hij, average_labels hij, average_third hi hj]
  push_cast
  ring

/-- Two labels in the third plane. -/
theorem average_two (hij : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) (P M : Multiset (I → ℝ)) (x : I) :
    average u v J (fun σ => labels i j P M σ * coord i m (σ x) ^ 2) =
      ((table u v J i j (spot x ::ₘ spot x ::ₘ P) M +
        table u v J i j P (spot x ::ₘ spot x ::ₘ M)) / 4 + spare u v J i j m P M x : ℝ) := by
  have he (σ : I → Spin N) : labels i j P M σ * coord i m (σ x) ^ 2 =
      1 / 4 * labels i j (spot x ::ₘ spot x ::ₘ P) M σ +
        1 / 4 * labels i j P (spot x ::ₘ spot x ::ₘ M) σ + labels i j P M σ * (bulk i j m x σ : ℂ) +
          Complex.I * (labels i j (spot x ::ₘ P) M σ * ((σ x).val m : ℂ)) +
            Complex.I * (labels i j P (spot x ::ₘ M) σ * ((σ x).val m : ℂ)) := by
    simp only [labels_left, labels_right, value_spot]
    rw [coord_third_sq i j m]
    ring
  have c1 : Continuous fun σ : I → Spin N => 1 / 4 * labels i j (spot x ::ₘ spot x ::ₘ P) M σ :=
    continuous_const.mul (continuous_labels i j _ _)
  have c2 : Continuous fun σ : I → Spin N => 1 / 4 * labels i j P (spot x ::ₘ spot x ::ₘ M) σ :=
    continuous_const.mul (continuous_labels i j _ _)
  have c3 := continuous_labels_bulk (i := i) (j := j) (m := m) P M x
  have c4 : Continuous fun σ : I → Spin N =>
      Complex.I * (labels i j (spot x ::ₘ P) M σ * ((σ x).val m : ℂ)) :=
    continuous_const.mul (continuous_labels_third _ _ x)
  have c5 : Continuous fun σ : I → Spin N =>
      Complex.I * (labels i j P (spot x ::ₘ M) σ * ((σ x).val m : ℂ)) :=
    continuous_const.mul (continuous_labels_third _ _ x)
  simp only [he]
  rw [average_three (A := fun σ => 1 / 4 * labels i j (spot x ::ₘ spot x ::ₘ P) M σ +
        1 / 4 * labels i j P (spot x ::ₘ spot x ::ₘ M) σ + labels i j P M σ * (bulk i j m x σ : ℂ))
      ((c1.add c2).add c3) c4 c5, average_three c1 c2 c3]
  simp only [average_const_mul]
  rw [average_labels hij, average_labels hij, average_bulk hij hj, average_third hi hj,
    average_third hi hj]
  push_cast
  ring

/-- One label against the exponential source. -/
theorem series_one (hij : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) (hP : P.card = k + 2) (c : ℂ) :
    average u v J (fun σ => labels i j P 0 σ * coord i m (σ x) *
        Complex.exp (c * conj (value i j W σ))) =
      c ^ (k + 1) / 2 * (near u v J i j P W x + c ^ 2 * mass u v J i j W (spot x ::ₘ P)) := by
  have hc : Continuous fun σ : I → Spin N => labels i j P 0 σ * coord i m (σ x) :=
    (continuous_labels i j P 0).mul ((continuous_coord i m).comp (continuous_apply x))
  have hn (n : ℕ) : average u v J (fun σ => labels i j P 0 σ * coord i m (σ x) *
      conj (value i j W σ) ^ n) = ((table u v J i j (spot x ::ₘ P) (Multiset.replicate n W) +
        table u v J i j P (spot x ::ₘ Multiset.replicate n W)) / 2 : ℝ) := by
    have h := average_one (u := u) (v := v) (J := J) hij hi hj P (Multiset.replicate n W) x
    simp only [← labels_power, mul_right_comm _ (conj _ ^ _)] at h
    exact h
  have h0 (n : ℕ) (h : n ≠ k + 3) :
      table u v J i j (spot x ::ₘ P) (Multiset.replicate n W) = 0 :=
    table_zero hij (by simp only [Multiset.card_cons, Multiset.card_replicate, hP]; omega)
  have h1 (n : ℕ) (h : n ≠ k + 1) :
      table u v J i j P (spot x ::ₘ Multiset.replicate n W) = 0 :=
    table_zero hij (by simp only [Multiset.card_cons, Multiset.card_replicate, hP]; omega)
  rw [average_series hc W c {k + 1, k + 3} fun n h => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    rw [hn, h0 n h.2, h1 n h.1]
    simp, Finset.sum_pair (by omega), hn, hn, h0 (k + 1) (by omega), h1 (k + 3) (by omega)]
  simp only [near, mass, Multiset.card_cons, hP, Nat.add_one_sub_one,
    show k + 2 + 1 = k + 3 from rfl]
  push_cast
  ring

/-- Two labels against the exponential source. -/
theorem series_two (hij : i ≠ j) (hi : m ≠ i) (hj : m ≠ j) (hP : P.card = k + 2) (c : ℂ) :
    average u v J (fun σ => labels i j P 0 σ * coord i m (σ x) ^ 2 *
        Complex.exp (c * conj (value i j W σ))) =
      c ^ k / 4 * (both u v J i j P W x + 4 * c ^ 2 * time u v J i j m P W x +
        c ^ 4 * mass u v J i j W (spot x ::ₘ spot x ::ₘ P)) := by
  have hc : Continuous fun σ : I → Spin N => labels i j P 0 σ * coord i m (σ x) ^ 2 :=
    (continuous_labels i j P 0).mul (((continuous_coord i m).comp (continuous_apply x)).pow 2)
  have hn (n : ℕ) : average u v J (fun σ => labels i j P 0 σ * coord i m (σ x) ^ 2 *
      conj (value i j W σ) ^ n) =
        ((table u v J i j (spot x ::ₘ spot x ::ₘ P) (Multiset.replicate n W) +
          table u v J i j P (spot x ::ₘ spot x ::ₘ Multiset.replicate n W)) / 4 +
            spare u v J i j m P (Multiset.replicate n W) x : ℝ) := by
    have h := average_two (u := u) (v := v) (J := J) hij hi hj P (Multiset.replicate n W) x
    simp only [← labels_power, mul_right_comm _ (conj _ ^ _)] at h
    exact h
  have h0 (n : ℕ) (h : n ≠ k + 4) :
      table u v J i j (spot x ::ₘ spot x ::ₘ P) (Multiset.replicate n W) = 0 :=
    table_zero hij (by simp only [Multiset.card_cons, Multiset.card_replicate, hP]; omega)
  have h1 (n : ℕ) (h : n ≠ k) :
      table u v J i j P (spot x ::ₘ spot x ::ₘ Multiset.replicate n W) = 0 :=
    table_zero hij (by simp only [Multiset.card_cons, Multiset.card_replicate, hP]; omega)
  have h2 (n : ℕ) (h : n ≠ k + 2) : spare u v J i j m P (Multiset.replicate n W) x = 0 :=
    spare_zero hij hi hj (by simp only [Multiset.card_replicate, hP]; omega)
  rw [average_series hc W c {k, k + 2, k + 4} fun n h => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    rw [hn, h0 n h.2.2, h1 n h.1, h2 n h.2.1]
    simp, Finset.sum_insert (by simp), Finset.sum_pair (by omega), hn, hn, hn,
    h0 k (by omega), h0 (k + 2) (by omega), h1 (k + 2) (by omega), h1 (k + 4) (by omega),
    h2 k (by omega), h2 (k + 4) (by omega)]
  simp only [both, time, mass, Multiset.card_cons, hP, Nat.add_sub_cancel,
    show k + 2 + 1 + 1 = k + 4 from rfl]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
