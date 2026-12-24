module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Radial
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Volterra
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! A reading of the transverse coordinates which is nonnegative at zero field
for all radii in the unit interval is nonnegative in every nonnegative field.
This is the mixture over shortened radii in
uniform-phase-diagram/arm/conditional.md, lines 25–41, in the only form used
later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory LeeYang PhaseDiagram LayerBridge.Capacity
open PhaseDiagram.Length (pole)
open scoped InnerProductSpace

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} (u v : E → I) (J : E → ℝ)
  (h : I → ℝ) (a : Fin N) (G : (I → SpinSpace N) → ℝ)

/-- The exponent on vectors of arbitrary length. -/
def ambient (τ : ℝ) (x : I → SpinSpace N) : ℝ :=
  ∑ e, J e * ⟪x (u e), x (v e)⟫_ℝ + τ * ∑ i, h i * x i a

def weighted (τ : ℝ) (x : I → SpinSpace N) : ℝ := Real.exp (ambient u v J h a τ x) * G x

variable [DecidableEq I]

/-- The total coupling between two sites. -/
def link (i k : I) : ℝ :=
  ∑ e, J e * ((if u e = i then if v e = k then 1 else 0 else 0) +
    (if v e = i then if u e = k then 1 else 0 else 0))

variable {J h a G}

omit [Fintype I] in
theorem link_nonneg (hJ : ∀ e, 0 ≤ J e) (i k : I) : 0 ≤ link u v J i k :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hJ e)
    (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))

theorem sum_link (i : I) (c : I → ℝ) :
    ∑ k, link u v J i k * c k = ∑ e, J e * ((if u e = i then c (v e) else 0) +
      (if v e = i then c (u e) else 0)) := by
  simp only [link, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  congr 2 <;> split_ifs <;> simp

omit [DecidableEq I] in
theorem contDiff_ambient (τ : ℝ) : ContDiff ℝ 1 (ambient (N := N) u v J h a τ) := by
  have hp (i : I) : ContDiff ℝ 1 fun x : I → SpinSpace N => x i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => SpinSpace N) i).contDiff
  unfold ambient
  refine (ContDiff.sum fun e _ => contDiff_const.mul
    ((hp (u e)).inner ℝ (hp (v e)))).add
      (contDiff_const.mul (ContDiff.sum fun i _ => contDiff_const.mul ?_))
  exact (EuclideanSpace.proj a : SpinSpace N →L[ℝ] ℝ).contDiff.comp (hp i)

omit [DecidableEq I] in
theorem contDiff_weighted (hG : ContDiff ℝ 1 G) (τ : ℝ) :
    ContDiff ℝ 1 (weighted u v J h a G τ) := (contDiff_ambient u v τ).exp.mul hG

/-- Move the vector at `i` along `a`. -/
def push (a : Fin N) (x : I → SpinSpace N) (i : I) (s : ℝ) : I → SpinSpace N :=
  x + Pi.single i (s • pole a)

/-- A function of the coordinates different from `a`. -/
def Transverse (a : Fin N) (G : (I → SpinSpace N) → ℝ) : Prop :=
  ∀ x y, (∀ i, ∀ k ≠ a, x i k = y i k) → G x = G y

omit [Fintype I] in
theorem Transverse.push {G : (I → SpinSpace N) → ℝ} (ht : Transverse a G) (x : I → SpinSpace N)
    (i : I) (s : ℝ) : G (Response.push a x i s) = G x := by
  refine ht _ _ fun l k hk => ?_
  by_cases hl : l = i
  · subst hl
    simp [Response.push, PhaseDiagram.Length.pole_apply, hk]
  · simp [Response.push, hl]

theorem hasDerivAt_ambient (τ : ℝ) (x : I → SpinSpace N) (i : I) :
    HasDerivAt (fun s : ℝ => ambient u v J h a τ (push a x i s))
      (τ * h i + ∑ k, link u v J i k * x k a) 0 := by
  have hx (k : I) : HasDerivAt (fun s : ℝ => push a x i s k)
      (if k = i then pole a else 0) 0 := by
    by_cases hk : k = i
    · subst hk
      simpa [push] using ((hasDerivAt_id (0:ℝ)).smul_const (pole a)).const_add (x k)
    · simpa [push, hk] using hasDerivAt_const (0:ℝ) (x k)
  have h0 (k : I) : push a x i 0 k = x k := by simp [push]
  have hp (y : SpinSpace N) : ⟪pole a, y⟫_ℝ = y a := by
    simp [pole, EuclideanSpace.inner_single_left]
  have h1 : HasDerivAt (fun s : ℝ => ∑ e, J e *
      ⟪push a x i s (u e), push a x i s (v e)⟫_ℝ)
      (∑ k, link u v J i k * x k a) 0 := by
    rw [sum_link]
    refine HasDerivAt.fun_sum fun e _ => ?_
    refine (((hx (u e)).inner ℝ (hx (v e))).const_mul (J e)).congr_deriv ?_
    rw [h0, h0]
    congr 1
    split_ifs <;> simp [hp, real_inner_comm (pole a), add_comm]
  have h2 : HasDerivAt (fun s : ℝ => ∑ k, h k * push a x i s k a) (h i) 0 := by
    have : h i = ∑ k, h k * (if k = i then 1 else 0) := by simp
    rw [this]
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul (h k) ?_
    refine ((EuclideanSpace.proj a : SpinSpace N →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hx k)).congr_deriv ?_
    split_ifs <;> simp [PhaseDiagram.Length.pole_apply]
  exact (h1.add (h2.const_mul τ)).congr_deriv (add_comm _ _)

theorem slope_weighted (hG : ContDiff ℝ 1 G) (ht : Transverse a G) (τ : ℝ)
    (x : I → SpinSpace N) (i : I) :
    slope (weighted u v J h a G τ) x i (pole a) =
      (τ * h i + ∑ k, link u v J i k * x k a) * weighted u v J h a G τ x := by
  have hz : push a x i 0 = x := by simp [push]
  have h1 : HasDerivAt (fun s : ℝ => weighted u v J h a G τ (push a x i s))
      (slope (weighted u v J h a G τ) x i (pole a)) 0 := by
    have hl : HasDerivAt (push a x i) (Pi.single i (pole a)) 0 := by
      refine hasDerivAt_pi.mpr fun k => ?_
      by_cases hk : k = i
      · subst hk
        simpa [push] using ((hasDerivAt_id (0:ℝ)).smul_const (pole a)).const_add (x k)
      · simpa [push, hk] using hasDerivAt_const (0:ℝ) (x k)
    have hf := (((contDiff_weighted (J := J) (h := h) (a := a) u v hG τ).differentiable
      one_ne_zero).differentiableAt (x := push a x i 0)).hasFDerivAt
    have := hf.comp_hasDerivAt 0 hl
    rwa [hz] at this
  have h2 := (hasDerivAt_ambient (J := J) (h := h) (a := a) u v τ x i).exp.mul_const (G x)
  rw [hz] at h2
  have he : (fun s : ℝ => weighted u v J h a G τ (push a x i s)) =
      fun s => Real.exp (ambient u v J h a τ (push a x i s)) * G x := by
    funext s
    rw [weighted, ht.push]
  rw [he] at h1
  rw [h1.unique h2, weighted]
  ring

variable (J h a G)

/-- The common factor which turns sphere averages into fluxes. -/
def factor (N : ℕ+) (r : I → ℝ) : ℝ := ∏ k, r k ^ (N.val - 2)

def value (τ : ℝ) (r : I → ℝ) : ℝ :=
  factor N r * ∫ σ, weighted u v J h a G τ (scale r σ) ∂prior I N

def moment (i : I) (τ : ℝ) (r : I → ℝ) : ℝ :=
  factor N r * ∫ σ, r i * (σ i).val a * weighted u v J h a G τ (scale r σ) ∂prior I N

variable {J h a G}

omit [Fintype E] [DecidableEq I] in
theorem continuous_integral_prior {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {F : X → (I → Spin N) → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun x => ∫ σ, F x σ ∂prior I N := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := prior I N) hF isCompact_univ

omit [Fintype E] [DecidableEq I] in
theorem continuous_factor : Continuous (factor (I := I) N) :=
  continuous_finsetProd _ fun k _ => (continuous_apply k).pow _

omit [DecidableEq I] in
theorem continuous_weighted (hG : Continuous G) :
    Continuous fun p : ℝ × (I → SpinSpace N) => weighted u v J h a G p.1 p.2 := by
  have hp (i : I) : Continuous fun p : ℝ × (I → SpinSpace N) => p.2 i :=
    (continuous_apply i).comp continuous_snd
  refine Continuous.mul (Real.continuous_exp.comp ?_) (hG.comp continuous_snd)
  exact (continuous_finsetSum _ fun e _ => continuous_const.mul ((hp _).inner (𝕜 := ℝ) (hp _))).add
    (continuous_fst.mul (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp (hp i))))

variable {X : Type*} [TopologicalSpace X] {z : X → ℝ} {q : X → I → ℝ} {w : X → I → Spin N}

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem Continuous.scale (hq : Continuous q) (hw : Continuous w) :
    Continuous fun x => scale (q x) (w x) := by
  have := (continuous_scale (I := I) (N := N)).comp (hq.prodMk hw)
  exact this

omit [DecidableEq I] in
theorem continuous_reading (hG : Continuous G) (hz : Continuous z) (hq : Continuous q)
    (hw : Continuous w) :
    Continuous fun x => weighted u v J h a G (z x) (Response.scale (q x) (w x)) := by
  have h1 : Continuous fun x => (z x, Response.scale (q x) (w x)) :=
    hz.prodMk (Continuous.scale hq hw)
  have h2 := (continuous_weighted (J := J) (h := h) (a := a) u v hG).comp h1
  exact h2

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem continuous_site (i : I) (a : Fin N) : Continuous fun σ : I → Spin N => (σ i).val a :=
  (EuclideanSpace.proj a).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))

omit [DecidableEq I] in
theorem continuous_value (hG : Continuous G) :
    Continuous (Function.uncurry (value u v J h a G)) :=
  (continuous_factor.comp continuous_snd).mul
    (continuous_integral_prior (F := fun p : ℝ × (I → ℝ) => fun σ =>
      weighted u v J h a G p.1 (scale p.2 σ)) (continuous_reading u v hG
        (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd))

omit [DecidableEq I] in
theorem continuous_moment_term (hG : Continuous G) (i : I) (hz : Continuous z)
    (hq : Continuous q) (hw : Continuous w) :
    Continuous fun x => q x i * (w x i).val a *
      weighted u v J h a G (z x) (Response.scale (q x) (w x)) := by
  have h1 : Continuous fun x => q x i := (continuous_apply i).comp hq
  have h2 : Continuous fun x => (w x i).val a := (continuous_site i a).comp hw
  exact (h1.mul h2).mul (continuous_reading u v hG hz hq hw)

omit [DecidableEq I] in
theorem continuous_moment (hG : Continuous G) (i : I) :
    Continuous (Function.uncurry (moment u v J h a G i)) :=
  (continuous_factor.comp continuous_snd).mul
    (continuous_integral_prior (F := fun p : ℝ × (I → ℝ) => fun σ =>
      p.2 i * (σ i).val a * weighted u v J h a G p.1 (scale p.2 σ))
        (continuous_moment_term u v hG i (continuous_fst.comp continuous_fst)
          (continuous_snd.comp continuous_fst) continuous_snd))

omit [DecidableEq I] in
theorem value_eq (hG : Continuous G) (τ : ℝ) (r : I → ℝ) :
    value u v J h a G τ r = value u v J h a G 0 r +
      ∫ s in (0:ℝ)..τ, ∑ i, h i * moment u v J h a G i s r := by
  have hd (s : ℝ) : HasDerivAt (fun z => value u v J h a G z r)
      (∑ i, h i * moment u v J h a G i s r) s := by
    have hB : Continuous (Function.uncurry fun (z : ℝ) (σ : I → Spin N) =>
        ∑ i, h i * (r i * (σ i).val a * weighted u v J h a G z (scale r σ))) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul
        (continuous_moment_term u v hG i continuous_fst continuous_const continuous_snd)
    have := (PhaseDiagram.Infrared.hasDerivAt_integral_compact (μ := prior I N)
      (fun z σ => weighted u v J h a G z (scale r σ)) _
      (fun z => continuous_reading u v hG continuous_const continuous_const continuous_id)
      hB (fun z σ => ?_) s).const_mul (factor N r)
    · refine this.congr_deriv ?_
      have hi (i : I) : Integrable (fun σ : I → Spin N =>
          h i * (r i * (σ i).val a * weighted u v J h a G s (scale r σ))) (prior I N) :=
        (continuous_const.mul (continuous_moment_term u v hG i continuous_const continuous_const
          continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [integral_finsetSum _ fun i _ => hi i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, moment]
      ring
    · have h1 : HasDerivAt (fun z : ℝ => ambient u v J h a z (scale r σ))
          (∑ i, h i * (r i * (σ i).val a)) z := by
        have := ((hasDerivAt_id z).mul_const (∑ i, h i * scale r σ i a)).const_add
          (∑ e, J e * ⟪scale r σ (u e), scale r σ (v e)⟫_ℝ)
        simpa [scale, ambient] using this
      refine (h1.exp.mul_const (G (scale r σ))).congr_deriv ?_
      rw [mul_right_comm, mul_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [weighted]
      ring
  have hc : Continuous fun s : ℝ => ∑ i, h i * moment u v J h a G i s r :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_moment u v hG i).comp (continuous_id.prodMk continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _)]
  ring

omit [Fintype E] in
theorem factor_update (r : I → ℝ) (i : I) (s : ℝ) :
    factor N (Function.update r i s) =
      s^(N.val - 2) * ∏ k ∈ Finset.univ.erase i, r k ^ (N.val - 2) := by
  rw [factor, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem moment_eq (hN : 2 ≤ N.val) (hG : ContDiff ℝ 1 G) (ht : Transverse a G) (i : I) (τ : ℝ)
    (r : I → ℝ) :
    moment u v J h a G i τ r = ∫ s in (0:ℝ)..r i,
      s * (τ * h i * value u v J h a G τ (Function.update r i s) +
        ∑ k, link u v J i k * moment u v J h a G k τ (Function.update r i s)) := by
  let P := ∏ k ∈ Finset.univ.erase i, r k ^ (N.val - 2)
  have hf := flux hN (contDiff_weighted (J := J) (h := h) (a := a) u v hG τ) r i a (r i)
  rw [Function.update_eq_self] at hf
  have h1 : moment u v J h a G i τ r = P * (r i ^ (N.val - 1) *
      ∫ σ, (σ i).val a * weighted u v J h a G τ (scale r σ) ∂prior I N) := by
    have hfac := factor_update (N := N) r i (r i)
    rw [Function.update_eq_self] at hfac
    rw [moment, hfac]
    simp only [mul_assoc, integral_const_mul]
    rw [show N.val - 1 = N.val - 2 + 1 by omega, pow_succ]
    ring
  rw [h1, hf, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  let q := Function.update r i s
  have hw : Continuous fun σ : I → Spin N => weighted u v J h a G τ (scale q σ) :=
    continuous_reading u v hG.continuous continuous_const continuous_const continuous_id
  have hi {F : (I → Spin N) → ℝ} (hF : Continuous F) : Integrable F (prior I N) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk (k : I) : Continuous fun σ : I → Spin N => link u v J i k *
      (q k * (σ k).val a * weighted u v J h a G τ (scale q σ)) :=
    continuous_const.mul ((continuous_const.mul (continuous_site k a)).mul hw)
  have h2 : (∫ σ, slope (weighted u v J h a G τ) (scale q σ) i (pole a) ∂prior I N) =
      τ * h i * (∫ σ, weighted u v J h a G τ (scale q σ) ∂prior I N) +
        ∑ k, link u v J i k *
          ∫ σ, q k * (σ k).val a * weighted u v J h a G τ (scale q σ) ∂prior I N := by
    simp only [← integral_const_mul]
    have i1 : Integrable (fun σ : I → Spin N => τ * h i * weighted u v J h a G τ (scale q σ))
      (prior I N) := hi (continuous_const.mul hw)
    have i2 : Integrable (fun σ : I → Spin N => ∑ k, link u v J i k *
      (q k * (σ k).val a * weighted u v J h a G τ (scale q σ))) (prior I N) :=
        hi (continuous_finsetSum _ fun k _ => hk k)
    rw [← integral_finsetSum _ fun k _ => hi (hk k), ← integral_add i1 i2]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [slope_weighted u v hG ht, add_mul, Finset.sum_mul, scale, PiLp.smul_apply,
      smul_eq_mul, mul_assoc]
  change P * (s^(N.val - 1) *
    ∫ σ, slope (weighted u v J h a G τ) (scale q σ) i (pole a) ∂prior I N) =
      s * (τ * h i * value u v J h a G τ q + ∑ k, link u v J i k * moment u v J h a G k τ q)
  rw [h2]
  simp only [value, moment]
  rw [show factor N q = s^(N.val - 2) * P from factor_update r i s,
    show N.val - 1 = N.val - 2 + 1 by omega, pow_succ]
  have hS : ∑ k, link u v J i k * (s^(N.val - 2) * P *
      ∫ σ, q k * (σ k).val a * weighted u v J h a G τ (scale q σ) ∂prior I N) =
        s^(N.val - 2) * P * ∑ k, link u v J i k *
          ∫ σ, q k * (σ k).val a * weighted u v J h a G τ (scale q σ) ∂prior I N := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hS]
  ring

/-- The smooth case. -/
theorem nonneg_of_smooth (hN : 2 ≤ N.val) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i)
    (hG : ContDiff ℝ 1 G) (ht : Transverse a G)
    (h0 : ∀ r ∈ box I, 0 ≤ ∫ σ, weighted u v J h a G 0 (scale r σ) ∂prior I N) :
    0 ≤ ∫ σ, weighted u v J h a G 1 (scale 1 σ) ∂prior I N := by
  have hr : (1 : I → ℝ) ∈ box I := fun _ => ⟨zero_le_one, le_rfl⟩
  have := volterra_nonneg (f := value u v J h a G) (g := moment u v J h a G) (h := h)
    (A := link u v J) (continuous_value u v hG.continuous)
    (continuous_moment u v hG.continuous) hh (link_nonneg u v hJ)
    (fun r hr => mul_nonneg (Finset.prod_nonneg fun k _ => pow_nonneg (hr k).1 _) (h0 r hr))
    (fun τ _ r _ => value_eq u v hG.continuous τ r)
    (fun i τ _ r _ => moment_eq u v hN hG ht i τ r) (τ := 1) ⟨zero_le_one, le_rfl⟩ hr
  simpa [value, factor] using this

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
