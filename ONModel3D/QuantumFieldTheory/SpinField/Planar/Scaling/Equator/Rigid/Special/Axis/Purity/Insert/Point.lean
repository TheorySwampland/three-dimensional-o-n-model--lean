module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A mesh family of readings in shrinking lattice boxes of one physical
radius acts on the physical space when it stands between two positive heats.
The norm is bounded by the prediction at a smaller wall, and heat on either
side adds to the two times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open scoped Topology

attribute [-instance] WithCStarModule.instCStarModuleComplex

/-- Readings in boxes of physical radius ρ, with a bounded prediction at every
larger radius. -/
structure Point (U : Ultrafilter ℕ) (t : ℕ → ℝ) (ρ : ℝ) where
  read : ℕ → Observable
  radius : ℕ → ℕ
  bounded : ∀ i, IsBoundedObservable (read i)
  depends : ∀ i, DependsOn (read i) (box (radius i) : Set Site)
  size : ∀ᶠ i in U, (radius i : ℝ) ≤ ρ * Real.exp (t i)
  price : ∀ δ > ρ, ∃ Q : ℝ, ∀ᶠ i in U, prediction (read i) ⌊δ * Real.exp (t i)⌋₊ ≤ Q

variable {U : Ultrafilter ℕ} {t : ℕ → ℝ} {ρ a b c δ : ℝ}

theorem scale_large (ht : Tendsto t U atTop) (K : ℝ) : ∀ᶠ i in U, K ≤ Real.exp (t i) :=
  (Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop K

/-- The wall of radius δ is far below the plane at the time a. -/
theorem wall_below (ht : Tendsto t U atTop) (hδ : 0 ≤ δ) (h : 16*δ < a) :
    ∀ᶠ i in U, 16*⌊δ * Real.exp (t i)⌋₊ ≤ 2 * count t a i := by
  filter_upwards [scale_large ht (2/(a-16*δ))] with i hi
  have hE := Real.exp_pos (t i)
  have hp : 0 < a - 16*δ := sub_pos.mpr h
  rw [div_le_iff₀ hp] at hi
  have h₁ : (⌊δ * Real.exp (t i)⌋₊ : ℝ) ≤ δ * Real.exp (t i) := Nat.floor_le (by positivity)
  have h₂ : Real.exp (t i) / 2 * a - 1 < (count t a i : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp (t i) / 2 * a)
    change _ < (⌊Real.exp (t i) / 2 * a⌋₊ : ℝ)
    linarith only [this]
  have h₃ : ((16*⌊δ * Real.exp (t i)⌋₊ : ℕ) : ℝ) ≤ ((2 * count t a i : ℕ) : ℝ) := by
    push_cast
    nlinarith only [hi,h₁,h₂,hE]
  exact_mod_cast h₃

theorem wall_large (ht : Tendsto t U atTop) (hδ : 0 < δ) (n : ℕ) :
    ∀ᶠ i in U, n ≤ ⌊δ * Real.exp (t i)⌋₊ := by
  filter_upwards [scale_large ht (n/δ)] with i hi
  refine Nat.le_floor ?_
  rw [mul_comm]
  exact (div_le_iff₀ hδ).mp hi

theorem count_add_bounds (hb : 0 ≤ b) (hc : 0 ≤ c) (i : ℕ) :
    count t b i + count t c i ≤ count t (b+c) i ∧
      count t (b+c) i ≤ count t b i + count t c i + 1 := by
  have hE := (Real.exp_pos (t i)).le
  have he : Real.exp (t i) / 2 * (b+c) = Real.exp (t i) / 2 * b + Real.exp (t i) / 2 * c := by ring
  have h₁ : 0 ≤ Real.exp (t i) / 2 * b := by positivity
  have h₂ : 0 ≤ Real.exp (t i) / 2 * c := by positivity
  change ⌊_⌋₊ + ⌊_⌋₊ ≤ ⌊_⌋₊ ∧ ⌊_⌋₊ ≤ ⌊_⌋₊ + ⌊_⌋₊ + 1
  rw [he]
  refine ⟨Nat.le_floor ?_,?_⟩
  · push_cast
    exact add_le_add (Nat.floor_le h₁) (Nat.floor_le h₂)
  · refine Nat.lt_succ_iff.mp ((Nat.floor_lt (add_nonneg h₁ h₂)).mpr ?_)
    push_cast
    linarith only [Nat.lt_floor_add_one (Real.exp (t i) / 2 * b),
      Nat.lt_floor_add_one (Real.exp (t i) / 2 * c)]

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)

namespace Point

variable (X : Point U t ρ)

/-- The lattice operator with the times a before and b after the reading. -/
def row (a b : ℝ) (i : ℕ) : Whole ν →L[ℂ] Whole ν :=
  sandwich hν (X.bounded i) (2 * count t a i) (2 * count t b i)

/-- The physical operator with the times a before and b after the reading. -/
def op (a b : ℝ) : Hilbert hν (nested_le U hW) ht →L[ℂ] Hilbert hν (nested_le U hW) ht :=
  physicalLimit hν hW ht (X.row hν a b)

/-- The boxes lie strictly below the wall of every larger radius. -/
theorem inside (hδ : ρ < δ) (n : ℕ) (ht : Tendsto t U atTop) :
    ∀ᶠ i in U, X.radius i + n ≤ ⌊δ * Real.exp (t i)⌋₊ := by
  filter_upwards [X.size,scale_large ht (n/(δ-ρ))] with i h₁ h₂
  rw [div_le_iff₀ (sub_pos.mpr hδ)] at h₂
  refine Nat.le_floor ?_
  push_cast
  linarith only [h₁,h₂]

/-- The reflected family. -/
def turn : Point U t ρ where
  read i := flip (X.read i)
  radius := X.radius
  bounded i := flip_bounded (X.bounded i)
  depends i := flip_depends (X.depends i)
  size := X.size
  price δ h := by simpa only [prediction_flip] using X.price δ h

theorem turn_turn : X.turn.turn = X := by
  have h : (fun i => flip (flip (X.read i))) = X.read := by
    funext i σ
    refine congrArg (X.read i) (funext fun u => congrArg σ ?_)
    simp [QFTInfra.Lattice.MaximalCorrelation.axisReflection]
  cases X
  simp only [turn] at h ⊢
  congr

end Point

/-- The norm of the operators of one family between two heats. -/
theorem point_bound (hν : IsFreeBoundaryState betaChi ν) (hB : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Ultrafilter ℕ) (t : ℕ → ℝ) (ρ : ℝ) (X : Point U t ρ) (a b δ Q : ℝ),
      Tendsto t U atTop → 0 ≤ ρ → ρ < δ → 16*δ < a → 16*δ < b →
      (∀ᶠ i in U, prediction (X.read i) ⌊δ * Real.exp (t i)⌋₊ ≤ Q) →
      ∀ᶠ i in U, ‖X.row hν a b i‖ ≤ C * Q := by
  obtain ⟨C,hC,h⟩ := sandwich_bound hν hB
  refine ⟨C,hC,?_⟩
  intro U t ρ X a b δ Q ht hρ hδ ha hb hQ
  have hδ₀ : 0 < δ := hρ.trans_lt hδ
  filter_upwards [hQ,wall_below ht hδ₀.le ha,wall_below ht hδ₀.le hb,wall_large ht hδ₀ 1,
    X.inside hδ 0 ht] with i h₁ h₂ h₃ h₄ h₅
  refine (h _ _ _ h₄ h₂ h₃ (X.read i) (X.bounded i) ((X.depends i).mono ?_)).trans
    (mul_le_mul_of_nonneg_left h₁ hC.le)
  exact Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega))

namespace Point

variable (X : Point U t ρ)

theorem tame (hB : Current.BoundedTwist) (ht : Tendsto t U atTop) (hρ : 0 ≤ ρ) (ha : 16*ρ < a)
    (hb : 16*ρ < b) : Tame U (X.row hν a b) := by
  obtain ⟨C,hC,h⟩ := point_bound hν hB
  let δ := (ρ + min a b / 16) / 2
  have hm : 16*ρ < min a b := lt_min ha hb
  have h₁ : ρ < δ := by unfold δ; linarith only [hm]
  have h₂ : 16*δ < min a b := by unfold δ; linarith only [hm]
  obtain ⟨Q,hQ⟩ := X.price δ h₁
  exact ⟨C*Q,h U t ρ X a b δ Q ht hρ h₁ (h₂.trans_le (min_le_left _ _))
    (h₂.trans_le (min_le_right _ _)) hQ⟩

theorem op_adjoint (hB : Current.BoundedTwist) (hρ : 0 ≤ ρ) (ha : 16*ρ < a) (hb : 16*ρ < b) :
    (X.op hν hW ht a b).adjoint = X.turn.op hν hW ht b a := by
  rw [op,op,← limit_adjoint hν hW ht (X.tame hν hB ht hρ ha hb)]
  congr 1
  funext i
  exact sandwich_adjoint hν (X.bounded i) _ _

/-- Heat before the reading adds to the second time. -/
theorem op_heat (hB : Current.BoundedTwist) (hρ : 0 ≤ ρ) (ha : 16*ρ < a) (hb : 16*ρ < b)
    (hc : 0 < c) : X.op hν hW ht a b * time hν (nested_le U hW) ht ((c:ℂ)*Complex.I) =
      X.op hν hW ht a (b+c) := by
  have hS := X.tame hν hB ht hρ ha hb
  obtain ⟨C,hC⟩ := hS
  have hS : Tame U (X.row hν a b) := ⟨C,hC⟩
  rw [op,op,← limit_heat hν hW ht hS hc]
  have hn (n : ℕ) : ‖step hν ^ n‖ ≤ 1 := Energy.contract_pow (step_norm hν) n
  have hT : Tame U fun i => X.row hν a b i * step hν ^ count t c i :=
    ⟨C,hC.mono fun i hi => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hn _)).trans hi)⟩
  refine limit_congr hν hW ht hT ?_
  have hb₀ : 0 < b := (mul_nonneg (by norm_num) hρ).trans_lt hb
  have hlim : Tendsto (fun i => |C| * (1 / ((count t c i : ℝ)+1))) U (𝓝 0) := by
    have hcount : Tendsto (fun i => (count t c i : ℝ)) U atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      exact tendsto_nat_floor_atTop.comp
        (((Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two).atTop_mul_const hc)
    have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_atTop_add_const_right _ 1 hcount)
    simpa only [mul_zero] using h.const_mul |C|
  refine squeeze_zero' (.of_forall fun i => norm_nonneg
    (X.row hν a b i * step hν ^ count t c i - X.row hν a (b+c) i)) ?_ hlim
  -- the two numbers of steps differ by at most one
  have hsmall : ∀ᶠ i in U, X.radius i ≤ 2 * count t a i ∧ X.radius i ≤ 2 * count t b i := by
    let δ := (ρ + min a b / 16) / 2
    have hm : 16*ρ < min a b := lt_min ha hb
    have h₁ : ρ < δ := by unfold δ; linarith only [hm]
    have h₂ : 16*δ < min a b := by unfold δ; linarith only [hm]
    filter_upwards [X.inside h₁ 0 ht,wall_below ht (hρ.trans h₁.le) (h₂.trans_le (min_le_left _ _)),
      wall_below ht (hρ.trans h₁.le) (h₂.trans_le (min_le_right _ _))] with i e₁ e₂ e₃
    omega
  filter_upwards [hC,hsmall] with i hi hs
  obtain ⟨h₁,h₂⟩ := count_add_bounds (t := t) hb₀.le hc.le i
  obtain ⟨n,hn₁⟩ := Nat.exists_eq_add_of_le h₁
  have hn₂ : n ≤ 1 := by omega
  have he : X.row hν a (b+c) i = X.row hν a b i * step hν ^ (count t c i + n) := by
    rw [row,hn₁,show 2*(count t b i + count t c i + n) = 2*count t b i + 2*(count t c i + n) by ring,
      sandwich_right hν (X.bounded i) (X.depends i) hs.1 hs.2,← step_pow]
    rfl
  have hd : X.row hν a b i * step hν ^ count t c i - X.row hν a (b+c) i =
      X.row hν a b i * (step hν ^ count t c i - step hν ^ (count t c i + n)) := by
    rw [he]
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [sub_apply,mul_apply_eq_comp,map_sub]
  rw [hd]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul (hi.trans (le_abs_self C)) ((power_change (step_positive hν) (step_norm hν) _ n).trans ?_)
    (norm_nonneg _) (abs_nonneg C)
  have : (n:ℝ) ≤ 1 := by exact_mod_cast hn₂
  gcongr

/-- Heat after the reading adds to the first time. -/
theorem heat_op (hB : Current.BoundedTwist) (hρ : 0 ≤ ρ) (ha : 16*ρ < a) (hb : 16*ρ < b)
    (hc : 0 < c) : time hν (nested_le U hW) ht ((c:ℂ)*Complex.I) * X.op hν hW ht a b =
      X.op hν hW ht (c+a) b := by
  have h := congrArg ContinuousLinearMap.adjoint (X.turn.op_heat hν hW ht hB hρ hb ha hc)
  have ha' : 16*ρ < a+c := by linarith only [ha,hc]
  have h₁ := X.turn.op_adjoint hν hW ht hB hρ hb ha
  have h₂ := X.turn.op_adjoint hν hW ht hB hρ hb ha'
  rw [turn_turn] at h₁ h₂
  have hz : 0 ≤ ((c:ℂ)*Complex.I).im := by simpa using hc.le
  have hstar : (time hν (nested_le U hW) ht ((c:ℂ)*Complex.I)).adjoint =
      time hν (nested_le U hW) ht ((c:ℂ)*Complex.I) := by
    have h₃ := time_star hν (nested_le U hW) ht hz
    rw [ContinuousLinearMap.star_eq_adjoint] at h₃
    rw [← h₃]
    congr 1
    simp
  rw [h₂,← ContinuousLinearMap.star_eq_adjoint,star_mul,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint,h₁,hstar] at h
  rw [h,add_comm a c]

end Point

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
