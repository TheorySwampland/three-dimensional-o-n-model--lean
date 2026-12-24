module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Exterior
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Bias

/-! Conditional estimates on an independent set of sites. A bound for every
exterior passes to the torus law, also against a weight which does not read
the set, uniform-phase-diagram/center/smooth.md, lines 63–70. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory LeeYang LayerBridge.Capacity PhaseDiagram

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T] [AddCommGroup T] {S : Finset T}
  {β : ℝ} {p : Site →+ T}

omit [DecidableEq T] in
theorem continuous_action (β : ℝ) (p : Site →+ T) : Continuous (action (N := N) β p) :=
  continuous_const.mul (continuous_torusEnergy N p)

omit [AddCommGroup T] in
theorem integrable_fill_right (S : Finset T) {F : (T → Spin N) → ℝ}
    (hF : Continuous F) :
    Integrable (fun η => ∫ ξ, F (fill S ξ η) ∂prior S N) (prior T N) := by
  have hc : Continuous fun x : (S → Spin N) × (T → Spin N) => F (fill S x.1 x.2) :=
    hF.comp (continuous_fill S)
  have hi : Integrable (fun x : (S → Spin N) × (T → Spin N) => F (fill S x.1 x.2))
      ((prior S N).prod (prior T N)) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact hi.integral_prod_right

/-- A bound for all exteriors, tested against a weight which does not read the set. -/
theorem mean_mul_le (hS : Independent p S) {Φ G : (T → Spin N) → ℝ} (hΦ : Continuous Φ)
    (hG : Continuous G) (h0 : ∀ η, 0 ≤ Φ η) (hl : ∀ ξ η, Φ (fill S ξ η) = Φ η) {b : ℝ}
    (hb : ∀ η, mean (potential fun s : S => field β p η s) (fun ξ => G (fill S ξ η)) ≤ b) :
    mean (action β p) (fun η => Φ η * G η) ≤ b * mean (action β p) Φ := by
  have hA := continuous_action (N := N) β p
  have hF : Continuous fun η => Φ η * G η * Real.exp (action β p η) := (hΦ.mul hG).mul hA.rexp
  have hR : Continuous fun η => Φ η * Real.exp (action β p η) := hΦ.mul hA.rexp
  have hle (η : T → Spin N) :
      ∫ ξ, Φ (fill S ξ η) * G (fill S ξ η) * Real.exp (action β p (fill S ξ η)) ∂prior S N ≤
        b * ∫ ξ, Φ (fill S ξ η) * Real.exp (action β p (fill S ξ η)) ∂prior S N := by
    let P := potential fun s : S => field β p η s
    have hP : 0 < partition P := LeeYang.partition_pos (continuous_potential _)
    have h1 : ∫ ξ, G (fill S ξ η) * Real.exp (P ξ) ∂prior S N ≤ b * partition P :=
      (div_le_iff₀ hP).mp (hb η)
    have e1 (ξ : S → Spin N) : Φ (fill S ξ η) * G (fill S ξ η) *
        Real.exp (action β p (fill S ξ η)) = Φ η * Real.exp (remainder β p S η) *
          (G (fill S ξ η) * Real.exp (P ξ)) := by
      rw [hl, action_fill hS, Real.exp_add]
      ring
    have e2 (ξ : S → Spin N) : Φ (fill S ξ η) * Real.exp (action β p (fill S ξ η)) =
        Φ η * Real.exp (remainder β p S η) * Real.exp (P ξ) := by
      rw [hl, action_fill hS, Real.exp_add]
      ring
    simp only [e1, e2, integral_const_mul]
    calc Φ η * Real.exp (remainder β p S η) * ∫ ξ, G (fill S ξ η) * Real.exp (P ξ) ∂prior S N ≤
          Φ η * Real.exp (remainder β p S η) * (b * partition P) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (h0 η) (Real.exp_pos _).le)
      _ = b * (Φ η * Real.exp (remainder β p S η) * ∫ ξ, Real.exp (P ξ) ∂prior S N) := by
        rw [partition]
        ring
  have h := integral_mono (integrable_fill_right S hF)
    ((integrable_fill_right S hR).const_mul b) hle
  rw [integral_const_mul, ← integral_fill S hF, ← integral_fill S hR] at h
  unfold mean
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (LeeYang.partition_pos hA).le

theorem abs_mean_le_of_condition (hS : Independent p S) {G : (T → Spin N) → ℝ}
    (hG : Continuous G) {b : ℝ}
    (hb : ∀ η, |mean (potential fun s : S => field β p η s) (fun ξ => G (fill S ξ η))| ≤ b) :
    |mean (action β p) G| ≤ b := by
  have hA := continuous_action (N := N) β p
  have h1 := mean_mul_le hS (Φ := fun _ => 1) continuous_const hG (fun _ => zero_le_one)
    (fun _ _ => rfl) fun η => (abs_le.mp (hb η)).2
  have h2 := mean_mul_le hS (Φ := fun _ => 1) (G := fun η => -G η) continuous_const hG.neg
    (fun _ => zero_le_one) (fun _ _ => rfl) (b := b) fun η => by
      rw [mean_neg]
      linarith only [(abs_le.mp (hb η)).1]
  simp only [one_mul, mean_const hA, mul_one, mean_neg] at h1 h2
  exact abs_le.mpr ⟨by linarith only [h2], h1⟩

namespace Wave

omit [AddCommGroup T]

variable (w : Wave (T × Fin 2))

/-- The wave in the coordinates over a set, with the other coordinates fixed. -/
def pull (S : Finset T) (u : T × Fin 2 → ℝ) : Wave (S × Fin 2) where
  Index := w.Index
  finite := w.finite
  coeff := w.coeff
  freq := fun m x => w.freq m (x.1.val, x.2)
  phase := fun m => w.phase m + ∑ x, if x.1 ∈ S then 0 else w.freq m x * u x

/-- Coordinates over a set joined to fixed coordinates elsewhere. -/
def join (S : Finset T) (v : S × Fin 2 → ℝ) (u : T × Fin 2 → ℝ) (x : T × Fin 2) : ℝ :=
  if h : x.1 ∈ S then v (⟨x.1,h⟩, x.2) else u x

theorem sum_join (S : Finset T) (f : T × Fin 2 → ℝ) :
    ∑ x : S × Fin 2, f (x.1.val, x.2) = ∑ x : T × Fin 2, if x.1 ∈ S then f x else 0 := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  exact Finset.sum_coe_sort S fun t => f (t,b)

theorem pull_value (S : Finset T) (v : S × Fin 2 → ℝ) (u : T × Fin 2 → ℝ) :
    (w.pull S u).value v = w.value (join S v u) := by
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : (w.pull S u).angle m v = w.angle m (join S v u) := by
    have h1 : ∑ x : S × Fin 2, w.freq m (x.1.val, x.2) * v x =
        ∑ x : S × Fin 2, w.freq m (x.1.val, x.2) * join S v u (x.1.val, x.2) :=
      Finset.sum_congr rfl fun x _ => by simp [join]
    change ∑ x : S × Fin 2, w.freq m (x.1.val, x.2) * v x +
      (w.phase m + ∑ x, if x.1 ∈ S then 0 else w.freq m x * u x) =
        ∑ x, w.freq m x * join S v u x + w.phase m
    rw [h1, sum_join S fun x => w.freq m x * join S v u x, add_left_comm,
      ← Finset.sum_add_distrib, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.1 ∈ S <;> simp [hx, join]
  rw [h]
  rfl

/-- The scale `r` on a set of sites and zero elsewhere. -/
def mask (C : Finset T) (r : ℝ) (x : T × Fin 2) : ℝ := if x.1 ∈ C then r else 0

/-- The wave only reads the sites of a set. -/
def Supported (W : Finset T) : Prop := ∀ m x, x.1 ∉ W → w.freq m x = 0

theorem smooth_pull (S : Finset T) (r : ℝ) (v : S × Fin 2 → ℝ) (u : T × Fin 2 → ℝ) :
    ((w.pull S u).smooth fun _ => r).value v = (w.smooth (mask S r)).value (join S v u) := by
  rw [← pull_value]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : (w.pull S u).spread (fun _ => r) m = w.spread (mask S r) m := by
    change ∑ x : S × Fin 2, (r * w.freq m (x.1.val, x.2))^2 = ∑ x, (mask S r x * w.freq m x)^2
    rw [sum_join S fun x => (r * w.freq m x)^2]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.1 ∈ S <;> simp [hx, mask]
  change w.coeff m * Real.exp (-(w.pull S u).spread (fun _ => r) m / 2) * _ =
    w.coeff m * Real.exp (-w.spread (mask S r) m / 2) * _
  rw [h]
  rfl

variable {w}

omit [DecidableEq T] in
theorem smooth_eq_of_supported {W : Finset T} (hw : w.Supported W) {s s' : T × Fin 2 → ℝ}
    (h : ∀ x, x.1 ∈ W → s x = s' x) (u : T × Fin 2 → ℝ) :
    (w.smooth s).value u = (w.smooth s').value u := by
  classical
  refine Finset.sum_congr rfl fun m _ => ?_
  have he : w.spread s m = w.spread s' m := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.1 ∈ W
    · rw [h x hx]
    · rw [hw m x hx, mul_zero, mul_zero]
  change w.coeff m * Real.exp (-w.spread s m / 2) * _ = w.coeff m * Real.exp (-w.spread s' m / 2) * _
  rw [he]
  rfl

end Wave

omit [AddCommGroup T] [Fintype T] in
theorem plane_fill (i j : Fin N) (ξ : S → Spin N) (η : T → Spin N) :
    plane i j (fill S ξ η) = Wave.join S (plane i j ξ) (plane i j η) := by
  funext x
  by_cases h : x.1 ∈ S <;> simp [plane, fill, Wave.join, h]

variable {i j : Fin N}

/-- The conditional bias of the smoothing over an independent set. -/
theorem abs_condition_bias_le (hN : 12 ≤ N.val) (hij : i ≠ j) (hβ : 0 ≤ β)
    (w : Wave (T × Fin 2)) {A : ℝ} (hA : ∀ u, |w.value u| ≤ A) {r : ℝ} (hr : 0 ≤ r)
    (η : T → Spin N) :
    |mean (potential fun s : S => field β p η s) (fun ξ =>
        w.value (plane i j (fill S ξ η)) -
          (w.smooth (Wave.mask S r)).value (plane i j (fill S ξ η)))| ≤
      r^2 * (A * Real.sqrt S.card * siteBound N (6*β)) := by
  have h := abs_mean_smooth_sub_le (k := fun s : S => field β p η s) hN hij
    (by positivity : 0 ≤ 6 * β) (fun s => field_sq_le p η s) (w.pull S (plane i j η)) (A := A)
    (fun u => by rw [Wave.pull_value]; exact hA _) hr
  simp only [Wave.smooth_pull, Wave.pull_value, ← plane_fill, Fintype.card_coe] at h
  have hc (v : Wave (T × Fin 2)) : Continuous fun ξ : S → Spin N =>
      v.value (plane i j (fill S ξ η)) :=
    (continuous_reading v i j).comp ((continuous_fill S).comp
      (continuous_id.prodMk continuous_const))
  rw [mean_sub _ (hc w) (hc (w.smooth (Wave.mask S r))) (continuous_potential _), abs_sub_comm]
  exact h

/-- The conditional exponential moment of the smoothing error. -/
theorem condition_exp_le (hN : 12 ≤ N.val) (hij : i ≠ j) (hβ : 0 ≤ β)
    (w : Wave (T × Fin 2)) {A : ℝ} (hA : ∀ u, |w.value u| ≤ A) {r : ℝ} (hr : 0 ≤ r)
    {z : ℝ} (hz : 0 ≤ z) (hzA : z * (2 * A) ≤ 1) (η : T → Spin N) :
    mean (potential fun s : S => field β p η s) (fun ξ => Real.exp (z *
        (w.value (plane i j (fill S ξ η)) -
          (w.smooth (Wave.mask S r)).value (plane i j (fill S ξ η))))) ≤
      Real.exp (z * (r^2 * (A * Real.sqrt S.card * siteBound N (6*β))) + (z * (2 * A))^2) := by
  let P := potential fun s : S => field β p η s
  let D (ξ : S → Spin N) : ℝ := w.value (plane i j (fill S ξ η)) -
    (w.smooth (Wave.mask S r)).value (plane i j (fill S ξ η))
  have hP : Continuous P := continuous_potential _
  have hc (v : Wave (T × Fin 2)) : Continuous fun ξ : S → Spin N =>
      v.value (plane i j (fill S ξ η)) :=
    (continuous_reading v i j).comp ((continuous_fill S).comp
      (continuous_id.prodMk continuous_const))
  have hD : Continuous D := (hc w).sub (hc (w.smooth (Wave.mask S r)))
  have hb (ξ : S → Spin N) : |z * D ξ| ≤ z * (2 * A) := by
    rw [abs_mul, abs_of_nonneg hz]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hz
    linarith only [hA (plane i j (fill S ξ η)),
      Wave.abs_smooth_le hA (Wave.mask S r) (plane i j (fill S ξ η))]
  have hzD : Continuous fun ξ => z * D ξ := continuous_const.mul hD
  have hle (ξ : S → Spin N) : Real.exp (z * D ξ) ≤ z * D ξ + (1 + (z * (2 * A))^2) := by
    have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ((hb ξ).trans hzA))).2
    have h2 := sq_le_sq' (abs_le.mp (hb ξ)).1 (abs_le.mp (hb ξ)).2
    linarith only [h1, h2]
  have h1 := mean_mono hP hzD.rexp (hzD.add continuous_const) hle
  have h2 := mean_add P (F := fun ξ => z * D ξ) (G := fun _ => 1 + (z * (2 * A))^2) hzD
    continuous_const hP
  rw [mean_const_mul, mean_const hP] at h2
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp
    (abs_condition_bias_le (S := S) (p := p) hN hij hβ w hA hr η)).2 hz
  refine h1.trans (h2.trans_le ?_)
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [h3]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
