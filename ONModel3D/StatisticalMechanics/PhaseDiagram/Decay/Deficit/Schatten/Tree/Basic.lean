module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Kernel
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-! The calculus of conditional means on a finite probability tree, used by
positive/dominance.md and positive/creation.md. The conditional mean is the average
with a stochastic kernel that is symmetric with respect to the weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree

open Finset

variable {Ω : Type} [Fintype Ω] (T : Tree Ω)
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {s t : ℕ}

/-! Known quantities. -/

variable {T}

theorem Known.mono {A : Type} {X : Ω → A} (h : T.Known s X) (hst : s ≤ t) : T.Known t X :=
  fun ω ω' k => h ω ω' (T.anti hst k)

theorem Known.comp {A B : Type} {X : Ω → A} (h : T.Known s X) (f : A → B) :
    T.Known s fun ω => f (X ω) := fun ω ω' k => congrArg f (h ω ω' k)

theorem Known.comp₂ {A B D : Type} {X : Ω → A} {Y : Ω → B} (h : T.Known s X) (k : T.Known s Y)
    (f : A → B → D) : T.Known s fun ω => f (X ω) (Y ω) :=
  fun ω ω' l => congrArg₂ f (h ω ω' l) (k ω ω' l)

theorem known_const {A : Type} (a : A) : T.Known s fun _ => a := fun _ _ _ => rfl

omit [Module ℝ E] in
theorem Known.sum {ι : Type} (I : Finset ι) {X : ι → Ω → E} (h : ∀ i ∈ I, T.Known s (X i)) :
    T.Known s fun ω => ∑ i ∈ I, X i ω :=
  fun ω ω' k => sum_congr rfl fun i hi => h i hi ω ω' k

variable (T)

theorem known_cond (s : ℕ) (X : Ω → E) : T.Known s (T.cond s X) := fun ω ω' h => by
  simp only [cond_apply, T.kernel_congr h]

/-! Linearity. -/

variable {T}

/-- A factor known at the time `s` leaves the conditional mean, for any bilinear product. -/
theorem cond_known_map {G A : Type} [AddCommGroup G] [Module ℝ G] {a : Ω → A}
    (h : T.Known s a) (f : A → E →ₗ[ℝ] G) (X : Ω → E) (ω : Ω) :
    T.cond s (fun ω => f (a ω) (X ω)) ω = f (a ω) (T.cond s X ω) := by
  simp only [cond_apply, map_sum, map_smul]
  refine sum_congr rfl fun ω' _ => ?_
  by_cases k : T.same s ω ω'
  · rw [h ω ω' k]
  · simp only [kernel, k, ite_false, zero_smul]

theorem cond_known_smul {a : Ω → ℝ} (h : T.Known s a) (X : Ω → E) :
    T.cond s (fun ω => a ω • X ω) = fun ω => a ω • T.cond s X ω :=
  funext fun ω => by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using
      cond_known_map (G := E) h (fun a : ℝ => a • (LinearMap.id : E →ₗ[ℝ] E)) X ω

theorem cond_known_mul {a : Ω → ℝ} (h : T.Known s a) (X : Ω → ℝ) :
    T.cond s (fun ω => a ω * X ω) = fun ω => a ω * T.cond s X ω := cond_known_smul h X

theorem cond_of_known {X : Ω → E} (h : T.Known s X) : T.cond s X = X := by
  funext ω
  rw [cond_apply]
  trans ∑ ω', T.kernel s ω ω' • X ω
  · refine sum_congr rfl fun ω' _ => ?_
    by_cases k : T.same s ω ω'
    · rw [h ω ω' k]
    · simp only [kernel, k, ite_false, zero_smul]
  · rw [← sum_smul, kernel_sum, one_smul]

variable (T)

theorem map_cond (f : E →ₗ[ℝ] F) (s : ℕ) (X : Ω → E) (ω : Ω) :
    f (T.cond s X ω) = T.cond s (fun ω => f (X ω)) ω := by
  simp only [cond_apply, map_sum, map_smul]

theorem cond_add (s : ℕ) (X Y : Ω → E) :
    T.cond s (fun ω => X ω + Y ω) = fun ω => T.cond s X ω + T.cond s Y ω := by
  funext ω
  simp only [cond_apply, smul_add, sum_add_distrib]

theorem cond_sub (s : ℕ) (X Y : Ω → E) :
    T.cond s (fun ω => X ω - Y ω) = fun ω => T.cond s X ω - T.cond s Y ω := by
  funext ω
  simp only [cond_apply, smul_sub, sum_sub_distrib]

theorem cond_smul (s : ℕ) (c : ℝ) (X : Ω → E) :
    T.cond s (fun ω => c • X ω) = fun ω => c • T.cond s X ω :=
  cond_known_smul (known_const c) X

theorem cond_sum {ι : Type} (I : Finset ι) (s : ℕ) (X : ι → Ω → E) :
    T.cond s (fun ω => ∑ i ∈ I, X i ω) = fun ω => ∑ i ∈ I, T.cond s (X i) ω := by
  funext ω
  simp only [cond_apply, smul_sum]
  exact sum_comm

theorem cond_const (s : ℕ) (a : E) : T.cond s (fun _ => a) = fun _ => a :=
  cond_of_known (known_const a)

theorem cond_cond (h : s ≤ t) (X : Ω → E) : T.cond s (T.cond t X) = T.cond s X := by
  funext ω
  simp only [cond_apply, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, T.kernel_comp h]

theorem cond_cond_of_ge (h : t ≤ s) (X : Ω → E) : T.cond s (T.cond t X) = T.cond t X :=
  cond_of_known ((T.known_cond t X).mono h)

/-! The mean. -/

theorem mean_pairing (f : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (s : ℕ) (X : Ω → E) (Y : Ω → F) :
    T.mean (fun ω => f (T.cond s X ω) (Y ω)) = T.mean fun ω => f (X ω) (T.cond s Y ω) := by
  simp only [mean, cond_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => sum_congr rfl fun ω' _ => ?_
  linear_combination f (X ω) (Y ω') * T.kernel_symm s ω' ω

theorem mean_cond_mul (s : ℕ) (X Y : Ω → ℝ) :
    T.mean (fun ω => T.cond s X ω * Y ω) = T.mean fun ω => X ω * T.cond s Y ω :=
  T.mean_pairing (LinearMap.mul ℝ ℝ) s X Y

theorem mean_cond (s : ℕ) (X : Ω → ℝ) : T.mean (T.cond s X) = T.mean X := by
  simpa [cond_const] using T.mean_cond_mul s X fun _ => 1

theorem mean_const (a : ℝ) : T.mean (fun _ => a) = a := by
  simp only [mean, ← sum_mul, T.total, one_mul]

theorem mean_add (X Y : Ω → ℝ) : T.mean (fun ω => X ω + Y ω) = T.mean X + T.mean Y := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (X Y : Ω → ℝ) : T.mean (fun ω => X ω - Y ω) = T.mean X - T.mean Y := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_mul (c : ℝ) (X : Ω → ℝ) : T.mean (fun ω => c * X ω) = c * T.mean X := by
  simp only [mean, mul_sum, mul_left_comm]

theorem mean_sum {ι : Type} (I : Finset ι) (X : ι → Ω → ℝ) :
    T.mean (fun ω => ∑ i ∈ I, X i ω) = ∑ i ∈ I, T.mean (X i) := by
  simp only [mean, mul_sum]
  exact sum_comm

variable {T}

theorem mean_mono {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) : T.mean X ≤ T.mean Y :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (T.pos ω).le

theorem mean_nonneg {X : Ω → ℝ} (h : ∀ ω, 0 ≤ X ω) : 0 ≤ T.mean X :=
  sum_nonneg fun ω _ => mul_nonneg (T.pos ω).le (h ω)

theorem cond_mono {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) (ω : Ω) : T.cond s X ω ≤ T.cond s Y ω := by
  simp only [cond_apply]
  exact sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (h ω') (T.kernel_nonneg s ω ω')

theorem cond_nonneg {X : Ω → ℝ} (h : ∀ ω, 0 ≤ X ω) (ω : Ω) : 0 ≤ T.cond s X ω := by
  rw [cond_apply]
  exact sum_nonneg fun ω' _ => mul_nonneg (T.kernel_nonneg s ω ω') (h ω')

/-! Convexity. -/

theorem cond_mem {C : Set E} (hC : Convex ℝ C) {X : Ω → E} (h : ∀ ω, X ω ∈ C) (ω : Ω) :
    T.cond s X ω ∈ C := by
  rw [cond_apply]
  exact hC.sum_mem (fun ω' _ => T.kernel_nonneg s ω ω') (T.kernel_sum s ω) fun ω' _ => h ω'

/-- Jensen's inequality for the conditional mean. -/
theorem map_cond_le {C : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ C φ) {X : Ω → E}
    (h : ∀ ω, X ω ∈ C) (ω : Ω) : φ (T.cond s X ω) ≤ T.cond s (fun ω => φ (X ω)) ω := by
  simp only [cond_apply]
  exact hφ.map_sum_le (fun ω' _ => T.kernel_nonneg s ω ω') (T.kernel_sum s ω) fun ω' _ => h ω'

theorem abs_cond_le (X : Ω → ℝ) (ω : Ω) : |T.cond s X ω| ≤ T.cond s (fun ω => |X ω|) ω := by
  simp only [cond_apply, smul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun ω' _ => ?_)
  rw [abs_mul, abs_of_nonneg (T.kernel_nonneg s ω ω')]

theorem cond_posSemidef {n : Type} {X : Ω → Matrix n n ℝ} (h : ∀ ω, (X ω).PosSemidef) (ω : Ω) :
    (T.cond s X ω).PosSemidef := by
  rw [cond_apply]
  exact Matrix.posSemidef_sum _ fun ω' _ => (h ω').smul (T.kernel_nonneg s ω ω')

/-- A cell of a regular tree sees every value at the next time. -/
theorem Regular.le_cond {κ : ℝ} (hT : T.Regular κ) {X : Ω → ℝ} (h : ∀ ω, 0 ≤ X ω)
    (k : T.Known (s+1) X) (ω : Ω) : κ * X ω ≤ T.cond s X ω := by
  have h1 : κ * (T.mass s ω) ≤ T.mass (s+1) ω := hT s ω
  have h2 : T.mass (s+1) ω * X ω ≤ T.mass s ω * T.cond s X ω := by
    simp only [cond, smul_eq_mul, mul_inv_cancel_left₀ (T.mass_pos s ω).ne']
    rw [mass, sum_mul]
    classical
    refine (sum_congr rfl fun ω' h' => ?_).trans_le
      (sum_le_sum_of_subset_of_nonneg (fun ω' h' => ?_) fun ω' _ _ =>
        mul_nonneg (T.pos ω').le (h ω'))
    · rw [k ω ω' (mem_filter.1 h').2]
    · exact mem_filter.2 ⟨mem_univ _, T.anti s.le_succ (mem_filter.1 h').2⟩
  have h3 := mul_le_mul_of_nonneg_right h1 (h ω)
  exact le_of_mul_le_mul_left (by linarith) (T.mass_pos s ω)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree
end
