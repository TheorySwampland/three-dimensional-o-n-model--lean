module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Lean
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Loss
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Shadow
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The change of the kernel pairing of two nonnegative sources in one spin. The
increase with the amplitude at x is carried by the paths which visit x, and the
mean weight of these paths is the product of the predictions of the two smeared
spins from the spin at x. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory Function
open Color
open Frozen (IsSelectedState)
open Mark (Axes)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {e u f : Spin N} {x : Site} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {P Q : Finset Site} {a b : Site → ℝ}

/-- The component along f, smeared with a source. -/
def smear (f : Spin N) (P : Finset Site) (a : Site → ℝ) : C(SpinConfiguration N, ℝ) :=
  ∑ x ∈ P, a x • component f x

theorem smear_apply (f : Spin N) (P : Finset Site) (a : Site → ℝ) (σ : SpinConfiguration N) :
    smear f P a σ = ∑ x ∈ P, a x * component f x σ := by
  simp [smear, ContinuousMap.sum_apply]

theorem resample_smear (β : ℝ) (S : Finset Site) (f : Spin N) (P : Finset Site) (a : Site → ℝ)
    (σ : SpinConfiguration N) : resample β S (smear f P a) σ =
      ∑ x ∈ P, a x * resample β S (component f x) σ := by
  simp only [← integral_updateLaw, smear_apply]
  rw [integral_finsetSum P fun x _ => ((component f x).continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _)).const_mul _]
  simp only [integral_const_mul]

theorem dependsOn_smear (f : Spin N) (P : Finset Site) (a : Site → ℝ) :
    DependsOn (smear f P a) (P : Set Site) := by
  intro σ τ h
  rw [smear_apply, smear_apply]
  exact Finset.sum_congr rfl fun x hx => by
    change _ * ⟪f.val, (σ x).val⟫_ℝ = _ * ⟪f.val, (τ x).val⟫_ℝ
    rw [h x hx]

/-- The unnormalized pairing of two sources. -/
def couple (β : ℝ) (u : Spin N) (P Q : Finset Site) (a b : Site → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ P, ∑ y ∈ Q, a x * b y * kernel β 0 (amplitude u.val σ) x y

/-- The weight of the paths which leave the region S. -/
def loss (β : ℝ) (u : Spin N) (S P Q : Finset Site) (a b : Site → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ P, ∑ y ∈ Q, a x * b y * (kernel β 0 (amplitude u.val σ) x y -
    inside β 0 S (amplitude u.val σ) x y)

theorem measurable_couple (hβ : 0 ≤ β) (u : Spin N) (P Q : Finset Site) (a b : Site → ℝ) :
    Measurable (couple β u P Q a b) :=
  Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (measurable_kernel hβ le_rfl (fun σ => amplitude_nonneg u.val σ)
      (continuous_amplitude u.val).measurable x y).const_mul _

theorem abs_couple_le (hβ : 0 ≤ β) (u : Spin N) (P Q : Finset Site) (a b : Site → ℝ)
    (σ : SpinConfiguration N) : |couple β u P Q a b σ| ≤ ∑ x ∈ P, ∑ y ∈ Q, |a x * b y| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_))
  rw [abs_mul, abs_of_nonneg (kernel_nonneg hβ le_rfl (amplitude_nonneg _ σ) x y)]
  exact mul_le_of_le_one_right (abs_nonneg _) (kernel_le_one hβ le_rfl u σ x y)

/-- The mean loss is at most the pairing of the predictions of the two sources. -/
theorem integral_loss_le (hN : 2 ≤ N.val) (hν : IsSelectedState β e 0 ν) (hβ : 0 < β)
    (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (hf : ⟪e.val, f.val⟫_ℝ = 0) (S P Q : Finset Site)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) : ∫ σ, loss β u S P Q a b σ ∂ν.toMeasure ≤
      ∫ σ, resample β S (smear f P a) σ * resample β S (smear f Q b) σ ∂ν.toMeasure := by
  have h1 (x y : Site) : Integrable (fun σ => a x * b y * (kernel β 0 (amplitude u.val σ) x y -
      inside β 0 S (amplitude u.val σ) x y)) ν.toMeasure :=
    ((integrable_kernel hβ.le le_rfl u x y).sub (integrable_inside hβ.le u S x y)).const_mul _
  let R (f : Spin N) (x : Site) : C(SpinConfiguration N, ℝ) :=
    ⟨_, continuous_resample β S (component f x)⟩
  have h2 (x y : Site) : Integrable (fun σ => a x * b y * (R f x σ * R f y σ)) ν.toMeasure :=
    ((R f x * R f y).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  have e1 : (fun σ => resample β S (smear f P a) σ * resample β S (smear f Q b) σ) =
      fun σ => ∑ x ∈ P, ∑ y ∈ Q, a x * b y * (R f x σ * R f y σ) := by
    funext σ
    rw [resample_smear, resample_smear, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    change _ = a x * b y * (resample β S (component f x) σ * resample β S (component f y) σ)
    ring
  simp only [loss]
  rw [e1, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => h1 x y,
    integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => h2 x y]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => h1 x y, integral_finsetSum _ fun y _ => h2 x y]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_kernel_sub_inside_le hN hν hβ hu hf S x y)
    (mul_nonneg (ha x) (hb y))

theorem amplitude_update (u : Spin N) (σ : SpinConfiguration N) (x : Site) (w : Spin N) :
    amplitude u.val (update σ x w) = update (amplitude u.val σ) x |⟪u.val, w.val⟫_ℝ| := by
  funext z
  by_cases h : z = x
  · subst h
    simp [amplitude]
  · simp [amplitude, h]

/-- The mean change of the pairing under one renewal at x. -/
theorem integral_couple_change_le (hN : 2 ≤ N.val) (hν : IsSelectedState β e 0 ν) (hβ : 0 < β)
    (hp : IsPureGibbsState β ν) (hu : 0 ≤ ⟪e.val, u.val⟫_ℝ) (hf : ⟪e.val, f.val⟫_ℝ = 0)
    (P Q : Finset Site) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (x : Site) :
    ∫ p, |couple β u P Q a b (update p.2 x p.1) - couple β u P Q a b p.2| ∂renewal β x ν ≤
      4 * (Real.exp (12 * |β|) * (√(∫ s, shadow β ν x (smear f P a) s ^ 2 ∂sphereLaw N) *
        √(∫ s, shadow β ν x (smear f Q b) s ^ 2 ∂sphereLaw N))) +
      2 * |∫ σ, couple β u P Q a b σ * lean β x (fun w => |⟪u.val, w.val⟫_ℝ|) σ ∂ν.toMeasure| := by
  have hg := ExternalField.isFieldGibbs_zero.mp hν.gibbs
  let c := Real.exp (12 * |β|)
  let G (a : Site → ℝ) (P : Finset Site) := ∫ s, shadow β ν x (smear f P a) s ^ 2 ∂sphereLaw N
  let A (w : Spin N) := |⟪u.val, w.val⟫_ℝ|
  let D := |∫ σ, couple β u P Q a b σ * lean β x A σ ∂ν.toMeasure|
  have hG (a : Site → ℝ) (P : Finset Site) : 0 ≤ G a P := integral_nonneg fun _ => sq_nonneg _
  have hA : Measurable A :=
    (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).abs.measurable
  have hK (x y : Site) : Measurable fun σ => kernel β 0 (amplitude u.val σ) x y :=
    measurable_kernel hβ.le le_rfl (fun σ => amplitude_nonneg u.val σ)
      (continuous_amplitude u.val).measurable x y
  let B := ∑ x ∈ P, ∑ y ∈ Q, |a x * b y|
  -- The bound for every small error.
  have key (ε : ℝ) (hε : 0 < ε) :
      ∫ p, |couple β u P Q a b (update p.2 x p.1) - couple β u P Q a b p.2| ∂renewal β x ν ≤
        4 * (√(c * G a P + ε) * √(c * G b Q + ε)) + 2 * D := by
    obtain ⟨r, h1, h2⟩ := ((eventually_resample_sq_le hp hg (dependsOn_smear f P a) x hε).and
      (eventually_resample_sq_le hp hg (dependsOn_smear f Q b) x hε)).exists
    let S := (box r).erase x
    have hS : x ∉ S := Finset.notMem_erase x _
    have hM (x y : Site) := measurable_inside hβ.le u S x y
    have h0 (σ : SpinConfiguration N) (x y : Site) : 0 ≤ kernel β 0 (amplitude u.val σ) x y -
        inside β 0 S (amplitude u.val σ) x y :=
      sub_nonneg.mpr (inside_le hβ.le le_rfl (amplitude_nonneg _ σ) S x y)
    have h3 := integral_change_le hg hA (measurable_couple hβ.le u P Q a b)
      (T := loss β u S P Q a b) (B := B) (Finset.measurable_sum _ fun x _ =>
        Finset.measurable_sum _ fun y _ => ((hK x y).sub (hM x y)).const_mul _)
      (abs_couple_le hβ.le u P Q a b) (fun σ => ?_)
      (fun σ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (ha x) (hb y)) (h0 σ x y)) (x := x) (fun σ w hw => ?_)
      fun σ w hw => ?_
    · refine h3.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
      refine (integral_loss_le hN hν hβ hu hf S P Q ha hb).trans ?_
      have hm (X : C(SpinConfiguration N, ℝ)) : MemLp (resample β S X) 2 ν.toMeasure :=
        (continuous_resample β S X).memLp_of_hasCompactSupport (.of_compactSpace _)
      refine ((le_abs_self _).trans (abs_integral_le_integral_abs.trans
        (Compact.integral_mul_le (hm _) (hm _)))).trans ?_
      exact mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_))
      rw [abs_mul, abs_of_nonneg (h0 σ x y)]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      have := inside_nonneg hβ.le 0 S (amplitude u.val σ) x y
      linarith [kernel_le_one hβ.le le_rfl u σ x y]
    · have : amplitude u.val (update σ x w) = amplitude u.val σ := by
        rw [amplitude_update]
        exact (congrArg _ hw).trans (update_eq_self x _)
      simp only [couple, this]
    · simp only [couple, loss, ← Finset.sum_sub_distrib, ← mul_sub]
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha y) (hb z))
      rw [amplitude_update]
      exact kernel_sub_le hβ.le le_rfl (amplitude_nonneg _ σ) hS ⟨abs_nonneg _, hw⟩ y z
  have hlim : Tendsto (fun ε => 4 * (√(c * G a P + ε) * √(c * G b Q + ε)) + 2 * D) (𝓝[>] 0)
      (𝓝 (4 * (√(c * G a P + 0) * √(c * G b Q + 0)) + 2 * D)) := by
    have : Continuous fun ε => 4 * (√(c * G a P + ε) * √(c * G b Q + ε)) + 2 * D := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)
  refine h.trans_eq ?_
  have hc : 0 ≤ c := (Real.exp_pos _).le
  rw [add_zero, add_zero, Real.sqrt_mul hc, Real.sqrt_mul hc]
  have : √c * √c = c := Real.mul_self_sqrt hc
  change 4 * (√c * √(G a P) * (√c * √(G b Q))) + 2 * D = 4 * (c * (√(G a P) * √(G b Q))) + 2 * D
  linear_combination 4 * (√(G a P) * √(G b Q)) * this

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
