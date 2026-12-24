module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Polynomial

/-! Passage of the variance bound from visible polynomials to finite waves,
uniform-phase-diagram/center/transport.md, (2) and (3). The potentials are
scaled slightly so that the bound on their second derivative is kept. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory Filter LeeYang LayerBridge.Capacity PhaseDiagram
open scoped Topology
open Projection (Poly ev visible continuous_ev)
open Response (tilt continuous_tilt)

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T] {i j e a : Fin N}

theorem sum_lifted_sq_le (hij : i ≠ j) (d : T × Fin N → ℝ) :
    ∑ y : T × Fin 2, d (lifted i j y) ^ 2 ≤ ∑ x, d x ^ 2 := by
  rw [← Finset.sum_image (s := Finset.univ) (g := lifted i j) (f := fun x => d x ^ 2)
    fun x _ y _ h => lifted_injective hij h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

theorem jetJet_form (w : Wave (T × Fin 2)) (d : T × Fin N → ℝ) (σ : T → Spin N) :
    ∑ x, ∑ z, d x * d z * w.jetJet i j x z σ = ∑ l : T × Fin 2, d (lifted i j l) *
      ∑ y : T × Fin 2, d (lifted i j y) * ((w.slope y).slope l).value (plane i j σ) := by
  have h1 (x : T × Fin N) : ∑ z, d x * d z * w.jetJet i j x z σ =
      d x * carry i j (fun y => ∑ l : T × Fin 2, d (lifted i j l) *
        ((w.slope y).slope l).value (plane i j σ)) x := by
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    refine (Wave.carry_sum Finset.univ (fun z y => carry i j
      (fun l => ((w.slope y).slope l).value (plane i j σ)) z) d x).symm.trans ?_
    simp only [sum_mul_carry]
  simp only [h1]
  rw [sum_mul_carry]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem abs_jet_le (w : Wave (T × Fin 2)) (x : T × Fin N) (σ : T → Spin N) :
    |w.jet i j x σ| ≤ ∑ m, |w.coeff m * carry i j (w.freq m) x| := by
  rw [Wave.jet_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [abs_mul, abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

theorem tendsto_of_abs_le {f : ℕ → ℝ} {x : ℝ} (h : ∀ n : ℕ, |f n - x| ≤ 1 / ((n : ℝ) + 1)) :
    Tendsto f atTop (𝓝 x) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm h tendsto_one_div_add_atTop_nhds_zero_nat

variable [AddCommGroup T] {β : ℝ} {p : Site →+ T}

/-- The bound for visible polynomials gives the bound for finite waves. -/
theorem waveVariance (hij : i ≠ j) (hei : e ≠ i) (hej : e ≠ j) (hai : a ≠ i) (haj : a ≠ j)
    (hP : PolynomialVariance β p e a) : WaveVariance β p i j e := by
  intro h hh w v hs
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n) : 0 < δ n := by positivity
  have hδ1 (n) : δ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  choose P hPv hPw using fun n => w.exists_polynomial hei hej hai haj (hδ n)
  choose V hVv hVw using fun n => v.exists_polynomial hei hej hai haj (hδ n)
  let c : ℝ := Fintype.card (T × Fin N)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  let q (n : ℕ) : ℝ := h / 4 / (h / 4 + c * δ n)
  have hden (n) : 0 < h / 4 + c * δ n := by have := hδ n; positivity
  have hq0 (n) : 0 ≤ q n := by have := hden n; positivity
  have hq1 (n) : q n ≤ 1 := by
    rw [div_le_one (hden n)]
    have := hδ n
    exact le_add_of_nonneg_right (by positivity)
  have hqt : Tendsto q atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => h / 4 + c * δ n) atTop (𝓝 (h / 4 + c * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    have h2 := (tendsto_const_nhds (x := h / 4)).div h1 (by simp; positivity)
    rw [mul_zero, add_zero, div_self (by positivity : h / 4 ≠ 0)] at h2
    exact h2
  let B (n : ℕ) : Poly T N := MvPolynomial.C (q n) * P n
  have hB (n) : B n ∈ visible T e a :=
    Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (q n)) (hPv n)
  have hev (n) (σ : T → Spin N) : ev (B n) σ = q n * ev (P n) σ := by
    simp [B, ev]
  have hquad (n) (σ : T → Spin N) (d : T × Fin N → ℝ) :
      |∑ x, ∑ z, d x * d z * ev (MvPolynomial.pderiv z (MvPolynomial.pderiv x (B n))) σ| ≤
        h / 4 * ∑ x, d x ^ 2 := by
    have hD : 0 ≤ ∑ x, d x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e1 (x z) : ev (MvPolynomial.pderiv z (MvPolynomial.pderiv x (B n))) σ =
        q n * ev (MvPolynomial.pderiv z (MvPolynomial.pderiv x (P n))) σ := by
      simp only [B, MvPolynomial.pderiv_C_mul]
      simp [ev]
    have e2 : ∑ x, ∑ z, d x * d z * ev (MvPolynomial.pderiv z (MvPolynomial.pderiv x (B n))) σ =
        q n * ∑ x, ∑ z, d x * d z *
          ev (MvPolynomial.pderiv z (MvPolynomial.pderiv x (P n))) σ := by
      simp only [e1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h1 : |∑ x, ∑ z, d x * d z * w.jetJet i j x z σ| ≤ h / 4 * ∑ x, d x ^ 2 := by
      rw [jetJet_form]
      exact (hs (fun y => d (lifted i j y)) (plane i j σ)).trans
        (mul_le_mul_of_nonneg_left (sum_lifted_sq_le hij d) (by positivity))
    have h2 : |∑ x, ∑ z, d x * d z * (ev (MvPolynomial.pderiv z
        (MvPolynomial.pderiv x (P n))) σ - w.jetJet i j x z σ)| ≤ c * δ n * ∑ x, d x ^ 2 := by
      have h3 : |∑ x, ∑ z, d x * d z * (ev (MvPolynomial.pderiv z
          (MvPolynomial.pderiv x (P n))) σ - w.jetJet i j x z σ)| ≤
          ∑ x, ∑ z, |d x| * |d z| * δ n := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_))
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hPw n σ).2.2 x z) (by positivity)
      have h4 : ∑ x, ∑ z, |d x| * |d z| * δ n = (∑ x, |d x|)^2 * δ n := by
        rw [sq, Finset.sum_mul_sum]
        simp only [Finset.sum_mul]
      have h5 : (∑ x, |d x|)^2 ≤ c * ∑ x, d x ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (T × Fin N)))
          (f := fun x => |d x|)
        simpa only [sq_abs, Finset.card_univ] using this
      rw [h4] at h3
      refine h3.trans ((mul_le_mul_of_nonneg_right h5 (hδ n).le).trans_eq (by ring))
    have h6 : |∑ x, ∑ z, d x * d z * ev (MvPolynomial.pderiv z
        (MvPolynomial.pderiv x (P n))) σ| ≤ (h / 4 + c * δ n) * ∑ x, d x ^ 2 := by
      have e3 : ∑ x, ∑ z, d x * d z * ev (MvPolynomial.pderiv z
          (MvPolynomial.pderiv x (P n))) σ = ∑ x, ∑ z, d x * d z * w.jetJet i j x z σ +
            ∑ x, ∑ z, d x * d z * (ev (MvPolynomial.pderiv z
              (MvPolynomial.pderiv x (P n))) σ - w.jetJet i j x z σ) := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [e3, add_mul]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    rw [e2, abs_mul, abs_of_nonneg (hq0 n)]
    refine (mul_le_mul_of_nonneg_left h6 (hq0 n)).trans_eq ?_
    rw [← mul_assoc, div_mul_cancel₀ _ (hden n).ne']
  have hmain (n) := hP h hh (B n) (V n) (hB n) (hVv n) (hquad n)
  have hT := continuous_tilt (N := N) β p e h
  obtain ⟨M, hM⟩ : ∃ M, ∀ σ, |tilt (N := N) β p e h σ| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hT.continuousOn
    exact ⟨M, fun σ => hM σ (Set.mem_univ σ)⟩
  have hPb (n) (σ : T → Spin N) : |ev (P n) σ| ≤ w.mass + 1 := by
    have h1 := abs_add_le (ev (P n) σ - w.value (plane i j σ)) (w.value (plane i j σ))
    rw [sub_add_cancel] at h1
    linarith only [h1, (hPw n σ).1, hδ1 n, w.abs_value_le (plane i j σ)]
  have hVb (n) (σ : T → Spin N) : |ev (V n) σ| ≤ v.mass + 1 := by
    have h1 := abs_add_le (ev (V n) σ - v.value (plane i j σ)) (v.value (plane i j σ))
    rw [sub_add_cancel] at h1
    linarith only [h1, (hVw n σ).1, hδ1 n, v.abs_value_le (plane i j σ)]
  let H (n : ℕ) (σ : T → Spin N) : ℝ := tilt β p e h σ + ev (B n) σ
  have hHc (n) : Continuous (H n) := hT.add (continuous_ev _)
  have hH : Continuous fun σ : T → Spin N => tilt β p e h σ + w.value (plane i j σ) :=
    hT.add (continuous_reading w i j)
  have hHb (n) (σ : T → Spin N) : |H n σ| ≤ M + (w.mass + 1) := by
    refine (abs_add_le _ _).trans (add_le_add (hM σ) ?_)
    rw [hev, abs_mul, abs_of_nonneg (hq0 n)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hq1 n)).trans (hPb n σ)
  have hHt (σ : T → Spin N) : Tendsto (fun n => H n σ) atTop
      (𝓝 (tilt β p e h σ + w.value (plane i j σ))) := by
    refine tendsto_const_nhds.add ?_
    simp only [hev]
    simpa only [one_mul] using hqt.mul (tendsto_of_abs_le fun n => (hPw n σ).1)
  have hVt (σ : T → Spin N) : Tendsto (fun n => ev (V n) σ) atTop
      (𝓝 (v.value (plane i j σ))) := tendsto_of_abs_le fun n => (hVw n σ).1
  have t1 := tendsto_mean hHc (fun n => continuous_ev (V n)) hH hHb hVb hHt hVt
  have t2 := tendsto_mean (Fs := fun n σ => ev (V n) σ * ev (V n) σ) hHc
    (fun n => (continuous_ev (V n)).mul (continuous_ev (V n))) hH hHb
    (K := (v.mass + 1) * (v.mass + 1)) (fun n σ => by
      rw [abs_mul]
      exact mul_le_mul (hVb n σ) (hVb n σ) (abs_nonneg _) ((abs_nonneg _).trans (hVb n σ))) hHt
    fun σ => (hVt σ).mul (hVt σ)
  let b (x : T × Fin N) : ℝ := ∑ m, |v.coeff m * carry i j (v.freq m) x|
  have hgrad (n) (σ : T → Spin N) (x) : |ev (MvPolynomial.pderiv x (V n)) σ| ≤ b x + 1 := by
    have h1 := abs_add_le (ev (MvPolynomial.pderiv x (V n)) σ - v.jet i j x σ) (v.jet i j x σ)
    rw [sub_add_cancel] at h1
    linarith only [h1, (hVw n σ).2.1 x, hδ1 n, abs_jet_le (i := i) (j := j) v x σ]
  have t3 := tendsto_mean (Fs := fun n σ => ∑ x, ev (MvPolynomial.pderiv x (V n)) σ ^ 2)
    (F := fun σ => ∑ x, v.jet i j x σ ^ 2) hHc
    (fun n => continuous_finsetSum _ fun x _ => (continuous_ev _).pow 2) hH hHb
    (K := ∑ x, (b x + 1)^2) (fun n σ => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgrad n σ x) 2) hHt
    fun σ => tendsto_finsetSum _ fun x _ =>
      (tendsto_of_abs_le fun n => (hVw n σ).2.1 x).pow 2
  have hfin := le_of_tendsto_of_tendsto' (t2.sub (t1.mul t1)) (t3.const_mul (2 / h)) hmain
  have hj (σ : T → Spin N) : ∑ x, v.jet i j x σ ^ 2 =
      ∑ y, (v.slope y).value (plane i j σ) ^ 2 := sum_carry_sq hij _
  simp only [hj] at hfin
  exact hfin

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
