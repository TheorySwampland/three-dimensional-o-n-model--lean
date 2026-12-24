module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Aligned
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Stokes
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Turn
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity

/-! The variance of a linear reading along a homogeneous field on a finite graph,
uniform-phase-diagram/arm/radial.md, lines 151–157. It is dominated by the
transverse two-point function, whose row sums are fixed by the rotation of
all spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection
open LayerBridge.Capacity (mean_const_mul mean_const covariance_add covariance_sub covariance_scale
  variance_nonneg mean_le)

section Variance

variable {I : Type} [Fintype I] {N : ℕ+} {H F G : (I → Spin N) → ℝ}

theorem covariance_const (hH : Continuous H) (c : ℝ) : covariance H F (fun _ => c) = 0 := by
  have h1 : mean H (fun σ => F σ * c) = c * mean H F := by
    rw [← mean_const_mul]
    exact congrArg _ (funext fun σ => mul_comm _ _)
  rw [covariance, h1, mean_const hH]
  ring

theorem variance_add_const (hH : Continuous H) (hF : Continuous F) (c : ℝ) :
    covariance H (fun σ => F σ + c) (fun σ => F σ + c) = covariance H F F := by
  have hc : Continuous fun σ => F σ + c := hF.add continuous_const
  rw [covariance_add hH hc hF continuous_const, covariance_const hH, add_zero, covariance_comm,
    covariance_add hH hF hF continuous_const, covariance_const hH, add_zero]

theorem variance_sub_le (hH : Continuous H) (hF : Continuous F) (hG : Continuous G) :
    covariance H (fun σ => F σ - G σ) (fun σ => F σ - G σ) ≤
      2 * covariance H F F + 2 * covariance H G G := by
  have hs : Continuous fun σ => F σ - G σ := hF.sub hG
  have ha : Continuous fun σ => F σ + G σ := hF.add hG
  have h1 := variance_nonneg hH ha
  rw [covariance_add hH ha hF hG, covariance_comm H _ F, covariance_comm H _ G,
    covariance_add hH hF hF hG, covariance_add hH hG hF hG] at h1
  rw [covariance_sub hH hs hF hG, covariance_comm H _ F, covariance_comm H _ G,
    covariance_sub hH hF hF hG, covariance_sub hH hG hF hG]
  linarith only [h1]

omit [Fintype I] in
theorem continuous_sum {κ : Type*} (s : Finset κ) {A : κ → (I → Spin N) → ℝ}
    (hA : ∀ i ∈ s, Continuous (A i)) : Continuous fun σ => ∑ i ∈ s, A i σ :=
  continuous_finsetSum s hA

theorem covariance_sum {κ : Type*} (hH : Continuous H) (hF : Continuous F) (t : Finset κ)
    {A : κ → (I → Spin N) → ℝ} (ht : ∀ i ∈ t, Continuous (A i)) :
    covariance H F (fun σ => ∑ i ∈ t, A i σ) = ∑ i ∈ t, covariance H F (A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using covariance_const (F := F) hH 0
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    rw [covariance_add hH hF (ht i (Finset.mem_insert_self i t))
      (continuous_sum t fun j hj => ht j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => ht j (Finset.mem_insert_of_mem hj)]

/-- The variance of a finite sum. -/
theorem variance_sum_le {κ : Type*} (hH : Continuous H) (s : Finset κ)
    {A : κ → (I → Spin N) → ℝ} (hA : ∀ i ∈ s, Continuous (A i)) :
    covariance H (fun σ => ∑ i ∈ s, A i σ) (fun σ => ∑ i ∈ s, A i σ) ≤
      s.card * ∑ i ∈ s, covariance H (A i) (A i) := by
  have hS := continuous_sum s hA
  rw [covariance_sum hH hS s hA]
  have h1 (i : κ) (hi : i ∈ s) : covariance H (fun σ => ∑ i ∈ s, A i σ) (A i) =
      ∑ j ∈ s, covariance H (A i) (A j) := by
    rw [covariance_comm, covariance_sum hH (hA i hi) s hA]
  rw [Finset.sum_congr rfl h1]
  have h2 (i j : κ) (hi : i ∈ s) (hj : j ∈ s) : covariance H (A i) (A j) ≤
      (covariance H (A i) (A i) + covariance H (A j) (A j)) / 2 := by
    have h3 := variance_nonneg hH ((hA i hi).sub (hA j hj))
    have hs : Continuous fun σ => A i σ - A j σ := (hA i hi).sub (hA j hj)
    change 0 ≤ covariance H (fun σ => A i σ - A j σ) (fun σ => A i σ - A j σ) at h3
    rw [covariance_sub hH hs (hA i hi) (hA j hj), covariance_comm H _ (A i),
      covariance_comm H _ (A j), covariance_sub hH (hA i hi) (hA i hi) (hA j hj),
      covariance_sub hH (hA j hj) (hA i hi) (hA j hj), covariance_comm H (A j) (A i)] at h3
    linarith only [h3]
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h2 i j hi hj).trans
    (le_of_eq ?_)
  simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_div]
  ring

end Variance

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : ℝ}

theorem mean_ev (S p : Poly I N) : mean (ev S) (ev p) = total S p / partition (ev S) := rfl

omit [Fintype I] in
/-- The rotation of all spins changes only the field term. -/
theorem rot_field [Fintype I] (hab : a ≠ b) (h : I → ℝ) :
    rot a b (fun _ => 1) (act a u v J h (0 : Poly I N)) = -∑ i, C (h i) * X (i, b) := by
  have h1 (e : E) : rot a b (fun _ => 1) (C (J e) * ∑ k, X (u e, k) * X (v e, k) : Poly I N) = 0 := by
    rw [← smul_eq_C_mul, Derivation.map_smul, map_sum]
    simp only [Derivation.leibniz, rot_X_ite hab, smul_eq_mul, mul_sub, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show X (u e, b) * X (v e, a) - X (u e, a) * X (v e, b) +
      (X (v e, b) * X (u e, a) - X (v e, a) * X (u e, b)) = (0 : Poly I N) by ring, smul_zero]
  have h2 (i : I) : rot a b (fun _ => 1) (C (h i) * X (i, a) : Poly I N) = -(C (h i) * X (i, b)) := by
    rw [← smul_eq_C_mul, Derivation.map_smul, rot_X_source hab, map_one, one_mul, smul_neg,
      smul_eq_C_mul]
  rw [act, map_add, map_add, map_sum, map_sum, map_zero, Finset.sum_eq_zero fun e _ => h1 e,
    Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_neg_distrib, add_zero, zero_add]

/-- The row sum of the transverse two-point function. -/
theorem ward_sum (hab : a ≠ b) (i : I) :
    h * ∑ j, total (act a u v J (fun _ => h) 0) (X (i, b) * X (j, b) : Poly I N) =
      total (act a u v J (fun _ => h) 0) (X (i, a)) := by
  let S : Poly I N := act a u v J (fun _ => h) 0
  have h1 := total_rot hab (fun _ => 1) S (X (i, b))
  rw [rot_X_target, map_one, one_mul, rot_field hab, mul_neg, ← sub_eq_add_neg, total_sub,
    sub_eq_zero, Finset.mul_sum, total_sum] at h1
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, total_C_mul]

theorem linear_variance_le (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : 0 < h) (x : I → ℝ) :
    covariance (Plane.energy a u v J (fun _ => h) 0) (fun σ : I → Spin N => ∑ i, x i * (σ i).val a)
        (fun σ => ∑ i, x i * (σ i).val a) ≤ (∑ i, x i ^ 2) / h := by
  let S : Poly I N := act a u v J (fun _ => h) 0
  let Z := partition (ev S)
  have hZ : 0 < Z := LeeYang.partition_pos (continuous_ev S)
  have hE : Plane.energy a u v J (fun _ => h) (0 : (I → Spin N) → ℝ) = ev S :=
    (Lift.energy_eq a u v J fun _ => h).symm
  have h1 := Lift.covariance_le (N := N) (u := u) (v := v) (h := fun _ => h) hab hJ
    (fun _ => hh.le) x
  rw [hE] at h1 ⊢
  let K (i j : I) := total S (X (i, b) * X (j, b))
  have hK (i j : I) : 0 ≤ K i j := total_nonneg (positive_act hJ fun _ => hh.le)
    ((positive_X _).mul (positive_X _))
  have hKs (i j : I) : K i j = K j i := by simp only [K, mul_comm]
  have hv (i : I) : Continuous fun σ : I → Spin N => (σ i).val a :=
    (continuous_ev (X (i, a))).congr fun σ => ev_X _ _
  have h2 : covariance (ev S) (fun σ : I → Spin N => ∑ i, x i * (σ i).val a)
      (fun σ => ∑ i, x i * (σ i).val a) = ∑ i, ∑ j, x i * x j *
        covariance (ev S) (fun σ : I → Spin N => (σ i).val a) (fun σ => (σ j).val a) := by
    have hx (i : I) : Continuous fun σ : I → Spin N => x i * (σ i).val a := continuous_const.mul (hv i)
    have hs := continuous_sum Finset.univ fun i (_ : i ∈ Finset.univ) => hx i
    rw [covariance_sum (continuous_ev S) hs _ fun i _ => hx i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covariance_comm, covariance_sum (continuous_ev S) (hx i) _ fun j _ => hx j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_scale, covariance_comm, covariance_scale, covariance_comm]
    ring
  rw [h2]
  refine h1.trans ?_
  have h3 (i j : I) : mean (ev S) (fun σ : I → Spin N => (σ i).val b * (σ j).val b) = K i j / Z := by
    rw [← mean_ev]
    exact congrArg _ (funext fun σ => by rw [ev_mul, ev_X, ev_X])
  have h4 (i : I) : ∑ j, K i j ≤ Z / h := by
    rw [le_div_iff₀ hh, mul_comm]
    refine (ward_sum (u := u) (v := v) (J := J) (h := h) hab i).trans_le ?_
    refine integral_mono (Projection.integrable_weight _ (continuous_ev _))
      ((continuous_ev S).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    exact (le_abs_self _).trans (abs_ev_X_le (i, a) σ)
  simp only [h3]
  have h5 : ∑ i, ∑ j, x i * x j * (K i j / Z) ≤ ∑ i, ∑ j, (x i ^ 2 + x j ^ 2) / 2 * (K i j / Z) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (x i - x j)])
        (div_nonneg (hK i j) hZ.le)
  have h6 : ∑ i, ∑ j, (x i ^ 2 + x j ^ 2) / 2 * (K i j / Z) = ∑ i, x i ^ 2 * ((∑ j, K i j) / Z) := by
    have e1 : ∑ i, ∑ j, x j ^ 2 * (K i j / Z) = ∑ i, ∑ j, x i ^ 2 * (K i j / Z) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hKs]
    have e2 : ∑ i, ∑ j, (x i ^ 2 + x j ^ 2) / 2 * (K i j / Z) =
        (∑ i, ∑ j, x i ^ 2 * (K i j / Z) + ∑ i, ∑ j, x j ^ 2 * (K i j / Z)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2, e1, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.mul_sum]
  refine h5.trans (h6.trans_le ?_)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_eq_mul_one_div (x i ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [div_le_iff₀ hZ, one_div_mul_eq_div]
  exact h4 i


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
