module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Color
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Approximation

/-! Sums of waves in disjoint windows. The gradient and the second derivative
do not mix the windows, uniform-phase-diagram/center/pressure.md, lines 16–32,
applied to the smoothed window readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

namespace Wave

variable {κ : Type*} [Fintype κ] {X : Type}

/-- The sum of a finite family of waves. -/
def total (P : Finset X) (w : X → Wave κ) : Wave κ where
  Index := Σ x : P, (w x).Index
  finite := inferInstance
  coeff := fun m => (w m.1).coeff m.2
  freq := fun m => (w m.1).freq m.2
  phase := fun m => (w m.1).phase m.2

theorem total_value (P : Finset X) (w : X → Wave κ) (u : κ → ℝ) :
    (total P w).value u = ∑ x ∈ P, (w x).value u := by
  rw [← Finset.sum_coe_sort P fun x => (w x).value u]
  exact Fintype.sum_sigma _

/-- A constant multiple of a wave. -/
def scale (z : ℝ) (w : Wave κ) : Wave κ := { w with coeff := fun m => z * w.coeff m }

theorem scale_value (z : ℝ) (w : Wave κ) (u : κ → ℝ) : (w.scale z).value u = z * w.value u := by
  rw [value, value, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _

theorem scale_slope (z : ℝ) (w : Wave κ) (k : κ) (u : κ → ℝ) :
    ((w.scale z).slope k).value u = z * (w.slope k).value u := by
  rw [slope_value, slope_value, mul_neg, Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun m _ => by simp only [scale]; ring_nf; rfl)

theorem total_slope (P : Finset X) (w : X → Wave κ) (k : κ) (u : κ → ℝ) :
    ((total P w).slope k).value u = ∑ x ∈ P, ((w x).slope k).value u :=
  total_value P (fun x => (w x).slope k) u

/-- The squared gradient of a bounded smoothed wave. -/
theorem sum_slope_sq_le {w : Wave κ} {A : ℝ} (hA : ∀ u, |w.value u| ≤ A) {r : ℝ} (hr : 0 < r)
    (u : κ → ℝ) : ∑ k, ((w.smooth fun _ => r).slope k).value u ^ 2 ≤ (A / r)^2 := by
  let a (k : κ) := ((w.smooth fun _ => r).slope k).value u
  have hs : 0 ≤ ∑ k, a k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA0 : 0 ≤ A / r := div_nonneg ((abs_nonneg _).trans (hA u)) hr.le
  have h := (le_abs_self _).trans (abs_slope_le hA hr a u)
  have he : ∑ k, a k * a k = Real.sqrt (∑ k, a k ^ 2) ^ 2 := by
    rw [Real.sq_sqrt hs]
    exact Finset.sum_congr rfl fun _ _ => (sq _).symm
  change ∑ k, a k * a k ≤ _ at h
  rw [he, sq] at h
  have h1 : Real.sqrt (∑ k, a k ^ 2) ≤ A / r := by
    rcases (Real.sqrt_nonneg (∑ k, a k ^ 2)).eq_or_lt with h0 | h0
    · rw [← h0]; exact hA0
    · exact le_of_mul_le_mul_right h h0
  calc ∑ k, a k ^ 2 = Real.sqrt (∑ k, a k ^ 2) ^ 2 := (Real.sq_sqrt hs).symm
    _ ≤ (A / r)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2

end Wave

variable {T : Type} [Fintype T] {X : Type} {P : Finset X} {W : X → Finset T}
  {w : X → Wave (T × Fin 2)} {n : ℕ} {A r : ℝ}

namespace Wave

theorem slope_eq_zero {w : Wave (T × Fin 2)} {W : Finset T} (h : w.Supported W)
    {x : T × Fin 2} (hx : x.1 ∉ W) (u : T × Fin 2 → ℝ) : (w.slope x).value u = 0 := by
  rw [slope_value, neg_eq_zero]
  exact Finset.sum_eq_zero fun m _ => by rw [h m x hx, mul_zero, zero_mul]

omit [Fintype T] in
theorem Supported.slope {w : Wave (T × Fin 2)} {W : Finset T} (h : w.Supported W)
    (x : T × Fin 2) : (w.slope x).Supported W := h

end Wave

/-- The gradient of the sum over disjoint windows. -/
theorem gradient_total_le (h : Windows P W w n A) (hr : 0 < r) (u : T × Fin 2 → ℝ) :
    ∑ y, ((Wave.total P fun x => (w x).smooth fun _ => r).slope y).value u ^ 2 ≤
      P.card * (A / r)^2 := by
  classical
  have he (y : T × Fin 2) : ((Wave.total P fun x => (w x).smooth fun _ => r).slope y).value u ^ 2 =
      ∑ x ∈ P, (((w x).smooth fun _ => r).slope y).value u ^ 2 := by
    rw [Wave.total_slope]
    by_cases hy : ∃ x ∈ P, y.1 ∈ W x
    · obtain ⟨x, hx, hyx⟩ := hy
      have h0 (z : X) (hz : z ∈ P) (hzx : z ≠ x) :
          (((w z).smooth fun _ => r).slope y).value u = 0 :=
        Wave.slope_eq_zero ((h.supported z hz).smooth _)
          (Finset.disjoint_left.mp (h.disjoint x hx z hz hzx.symm) hyx) u
      rw [Finset.sum_eq_single x h0 (fun hn => absurd hx hn),
        Finset.sum_eq_single x (fun z hz hzx => by rw [h0 z hz hzx]; exact zero_pow two_ne_zero)
          (fun hn => absurd hx hn)]
    · have h0 (z : X) (hz : z ∈ P) : (((w z).smooth fun _ => r).slope y).value u = 0 :=
        Wave.slope_eq_zero ((h.supported z hz).smooth _) (fun hm => hy ⟨z, hz, hm⟩) u
      rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun z hz => by
        rw [h0 z hz]; exact zero_pow two_ne_zero]
      exact zero_pow two_ne_zero
  simp only [he]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun x hx => Wave.sum_slope_sq_le (h.bound x hx) hr u).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The second derivative of the sum over disjoint windows. -/
theorem hessian_total_le (h : Windows P W w n A) (hA : 0 ≤ A) (hr : 0 < r)
    (d u : T × Fin 2 → ℝ) :
    |∑ l, d l * ∑ y, d y *
        (((Wave.total P fun x => (w x).smooth fun _ => r).slope y).slope l).value u| ≤
      2 * A / r^2 * ∑ y, d y ^ 2 := by
  classical
  let v (x : X) := (w x).smooth fun _ => r
  let g (x : X) (y : T × Fin 2) : ℝ := if y.1 ∈ W x then d y else 0
  have hs (y l : T × Fin 2) : (((Wave.total P v).slope y).slope l).value u =
      ∑ x ∈ P, (((v x).slope y).slope l).value u :=
    Wave.total_value P (fun x => ((v x).slope y).slope l) u
  have hg (x : X) (hx : x ∈ P) : ∑ l, d l * ∑ y, d y * (((v x).slope y).slope l).value u =
      ∑ l, g x l * ∑ y, g x y * (((v x).slope y).slope l).value u := by
    have hS : (v x).Supported (W x) := (h.supported x hx).smooth _
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l.1 ∈ W x
    · have hy (y : T × Fin 2) : d y * (((v x).slope y).slope l).value u =
          g x y * (((v x).slope y).slope l).value u := by
        by_cases hy : y.1 ∈ W x
        · simp only [g, hy, ite_true]
        · have h0 : (((v x).slope y).slope l).value u = 0 := by
            have hz (u : T × Fin 2 → ℝ) : ((v x).slope y).value u =
                (Wave.const (T × Fin 2) 0).value u := by
              rw [Wave.slope_eq_zero hS hy, Wave.const_value]
            rw [Wave.slope_congr hz, Wave.slope_value, neg_eq_zero]
            exact Finset.sum_eq_zero fun m _ => by simp [Wave.const]
          rw [h0, mul_zero, mul_zero]
      simp only [hy, g, hl, ite_true]
    · have h0 (y : T × Fin 2) : (((v x).slope y).slope l).value u = 0 :=
        Wave.slope_eq_zero (hS.slope y) hl u
      simp only [h0, mul_zero, Finset.sum_const_zero]
  have he : ∑ l, d l * ∑ y, d y * (((Wave.total P v).slope y).slope l).value u =
      ∑ x ∈ P, ∑ l, g x l * ∑ y, g x y * (((v x).slope y).slope l).value u := by
    rw [← Finset.sum_congr rfl hg]
    simp only [hs, Finset.mul_sum]
    rw [Finset.sum_comm (s := P)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
  change |∑ l, d l * ∑ y, d y * (((Wave.total P v).slope y).slope l).value u| ≤ _
  rw [he]
  have h1 : ∑ x ∈ P, ∑ y, g x y ^ 2 ≤ ∑ y, d y ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : ∃ x ∈ P, y.1 ∈ W x
    · obtain ⟨x, hx, hyx⟩ := hy
      rw [Finset.sum_eq_single x (fun z hz hzx => ?_) (fun hn => absurd hx hn)]
      · simp only [g, hyx, ite_true, le_refl]
      · have := Finset.disjoint_left.mp (h.disjoint x hx z hz hzx.symm) hyx
        simp [g, this]
    · rw [Finset.sum_eq_zero fun z hz => ?_]
      · exact sq_nonneg _
      · have : y.1 ∉ W z := fun hm => hy ⟨z, hz, hm⟩
        simp [g, this]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x hx =>
    Wave.abs_slope_slope_le (h.bound x hx) hr (g x) u).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
