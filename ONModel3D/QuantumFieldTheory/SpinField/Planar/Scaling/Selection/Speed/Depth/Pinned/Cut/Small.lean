module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Cut.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Decay.Lateral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab.Reading
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Readings whose normalized lateral averages are of order one after
their mean is removed. They form a class closed under sums, and contain
every local reading of order one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement (Invariant)
open Slab
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {B s n : ℕ} {t : Fin 3} {C D : ℝ} {X Y : C(Ω,ℝ)}

theorem size_add (ν : ProbabilityMeasure Ω) (X Y : C(Ω,ℝ)) : size ν (X+Y) ≤ size ν X + size ν Y := by
  rw [← norm_cls,← norm_cls,← norm_cls,map_add]
  exact norm_add_le _ _

theorem size_smul (ν : ProbabilityMeasure Ω) (a : ℝ) (X : C(Ω,ℝ)) : size ν (a•X) = |a| * size ν X := by
  rw [← norm_cls,← norm_cls,map_smul,norm_smul,Real.norm_eq_abs]

theorem size_move (hν : IsFreeBoundaryState betaChi ν) (a : Site) (X : C(Ω,ℝ)) : size ν (X.comp (move a)) = size ν X := by
  have hp := (Threshold.state_of_free hν).stationary a
  have h := integral_map hp.aemeasurable (X^2).continuous.aestronglyMeasurable (μ := ν.toMeasure)
  rw [hp.map_eq] at h
  exact congrArg Real.sqrt h.symm

/-- The reading minus its mean. -/
@[expose] noncomputable def centre (ν : ProbabilityMeasure Ω) (X : C(Ω,ℝ)) : C(Ω,ℝ) := X - ContinuousMap.const Ω (∫ σ, X σ ∂ν.toMeasure)

theorem centre_apply (ν : ProbabilityMeasure Ω) (X : C(Ω,ℝ)) (σ : Ω) : centre ν X σ = X σ - ∫ τ, X τ ∂ν.toMeasure := rfl

theorem centre_add (ν : ProbabilityMeasure Ω) (X Y : C(Ω,ℝ)) : centre ν (X+Y) = centre ν X + centre ν Y := by
  ext σ
  have h : (∫ τ, (X+Y) τ ∂ν.toMeasure) = (∫ τ, X τ ∂ν.toMeasure) + ∫ τ, Y τ ∂ν.toMeasure :=
    integral_add (integrable_map X ν) (integrable_map Y ν)
  rw [ContinuousMap.add_apply,centre_apply,centre_apply,centre_apply,h,ContinuousMap.add_apply]
  ring

theorem centre_smul (ν : ProbabilityMeasure Ω) (a : ℝ) (X : C(Ω,ℝ)) : centre ν (a•X) = a • centre ν X := by
  ext σ
  have h : (∫ τ, (a•X) τ ∂ν.toMeasure) = a * ∫ τ, X τ ∂ν.toMeasure := integral_const_mul _ _
  rw [ContinuousMap.smul_apply,centre_apply,centre_apply,h,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem centre_mean (ν : ProbabilityMeasure Ω) (X : C(Ω,ℝ)) : (∫ σ, centre ν X σ ∂ν.toMeasure) = 0 := by
  simp only [centre_apply]
  rw [integral_sub (integrable_map X ν) (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]

theorem centre_move (hν : IsFreeBoundaryState betaChi ν) (a : Site) (X : C(Ω,ℝ)) : centre ν (X.comp (move a)) = (centre ν X).comp (move a) := by
  have hp := (Threshold.state_of_free hν).stationary a
  have h := integral_map hp.aemeasurable X.continuous.aestronglyMeasurable (μ := ν.toMeasure)
  rw [hp.map_eq] at h
  ext σ
  exact congrArg (X (move a σ) - ·) h.symm

theorem lateral_add (t : Fin 3) (s n : ℕ) (X Y : C(Ω,ℝ)) : lateral t s n (X+Y) = lateral t s n X + lateral t s n Y := by
  simp only [lateral,ContinuousMap.add_comp,sum_add_distrib,smul_add]

theorem lateral_smul (t : Fin 3) (s n : ℕ) (a : ℝ) (X : C(Ω,ℝ)) : lateral t s n (a•X) = a • lateral t s n X := by
  simp only [lateral,ContinuousMap.smul_comp,← smul_sum]
  exact smul_comm _ _ _

theorem lateral_move (t : Fin 3) (s n : ℕ) (a : Site) (X : C(Ω,ℝ)) :
    lateral t s n (X.comp (move a)) = (lateral t s n X).comp (move a) := by
  ext σ
  simp only [lateral,ContinuousMap.smul_apply,ContinuousMap.sum_apply,ContinuousMap.comp_apply,move_move]
  simp only [add_comm a]

/-- Lateral averages of the centred reading, for all large windows. -/
@[expose] def Small (ν : ProbabilityMeasure Ω) (t : Fin 3) (s : ℕ) (C : ℝ) (X : C(Ω,ℝ)) : Prop :=
  ∀ᶠ n in atTop, size ν (lateral t s n (centre ν X)) ≤ C

theorem Small.mono (h : Small ν t s C X) (hC : C ≤ D) : Small ν t s D X :=
  Filter.Eventually.mono h fun _ h => h.trans hC

theorem Small.add (h : Small ν t s C X) (h' : Small ν t s D Y) : Small ν t s (C+D) (X+Y) := by
  filter_upwards [h,h'] with n h h'
  rw [centre_add,lateral_add]
  exact (size_add ..).trans (add_le_add h h')

theorem Small.smul (h : Small ν t s C X) (a : ℝ) : Small ν t s (|a| * C) (a•X) := by
  filter_upwards [h] with n h
  rw [centre_smul,lateral_smul,size_smul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg a)

theorem Small.neg (h : Small ν t s C X) : Small ν t s C (-X) := by
  have := h.smul (-1)
  rwa [abs_neg,abs_one,one_mul,neg_one_smul] at this

theorem Small.sub (h : Small ν t s C X) (h' : Small ν t s D Y) : Small ν t s (C+D) (X-Y) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem Small.sum {I : Type*} (S : Finset I) {c : I → ℝ} {F : I → C(Ω,ℝ)} (h : ∀ i ∈ S, Small ν t s (c i) (F i)) :
    Small ν t s (∑ i ∈ S, c i) (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine .of_forall fun n => ?_
    have h₀ : centre ν (0 : C(Ω,ℝ)) = (0:ℝ) • centre ν (0 : C(Ω,ℝ)) := by
      rw [← centre_smul ν 0 0,smul_zero]
    rw [sum_empty,sum_empty,h₀,lateral_smul,size_smul,abs_zero,zero_mul]
  | insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem centre_grows (hB : 1 ≤ B) (h : Grows ν B X) : Grows ν (2*B) (centre ν X) := by
  intro k hk
  let a := ∫ σ, X σ ∂ν.toMeasure
  have h₁ : |a| ≤ ((B:ℕ):ℝ)^B := by
    refine abs_integral_le_integral_abs.trans ?_
    have := h 1 le_rfl
    simpa only [pow_one,mul_one] using this
  have hi : Integrable (fun σ => |X σ|^k) ν.toMeasure :=
    (X.continuous.abs.pow k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ (σ : Ω) : |centre ν X σ|^k ≤ 2^(k-1) * (|X σ|^k + |a|^k) :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) k).trans (add_pow_le (abs_nonneg _) (abs_nonneg _) k)
  have hBk : 1 ≤ B*k := Nat.mul_pos hB hk
  have h₃ : |a|^k ≤ ((B*k : ℕ):ℝ)^(B*k) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) h₁ k).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_mul_of_pos_right B hk) _
  have h₄ : (∫ σ, |centre ν X σ|^k ∂ν.toMeasure) ≤ 2^(k-1) * (((B*k : ℕ):ℝ)^(B*k) + ((B*k : ℕ):ℝ)^(B*k)) := by
    refine (integral_mono_of_nonneg (.of_forall fun σ => pow_nonneg (abs_nonneg _) k)
      ((hi.add (integrable_const _)).const_mul _) (.of_forall h₂)).trans ?_
    have e : (∫ σ, (|X σ|^k + |a|^k) ∂ν.toMeasure) = (∫ σ, |X σ|^k ∂ν.toMeasure) + |a|^k := by
      rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
    change (∫ σ, 2^(k-1) * (|X σ|^k + |a|^k) ∂ν.toMeasure) ≤ _
    rw [integral_const_mul,e]
    exact mul_le_mul_of_nonneg_left (add_le_add (h k hk) h₃) (by positivity)
  have h₅ : (2:ℝ)^(k-1) * (((B*k : ℕ):ℝ)^(B*k) + ((B*k : ℕ):ℝ)^(B*k)) = 2^k * ((B*k : ℕ):ℝ)^(B*k) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel,pow_succ]
    ring
  have h₆ : (2:ℝ)^k * ((B*k : ℕ):ℝ)^(B*k) ≤ (2 * ((B*k : ℕ):ℝ))^(B*k) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left k hB)) (by positivity)
  have h₇ : (1:ℝ) ≤ ((B*k : ℕ):ℝ) := by exact_mod_cast hBk
  refine h₄.trans (h₅.trans_le (h₆.trans ?_))
  rw [show ((2*B*k : ℕ):ℝ) = 2 * ((B*k : ℕ):ℝ) by push_cast; ring]
  exact pow_le_pow_right₀ (by linarith only [h₇]) (by rw [mul_assoc]; omega)

theorem centre_reads {S : Set Site} (h : DependsOn X S) : DependsOn (centre ν X) S :=
  fun _ _ he => congrArg (· - _) (h he)

theorem centre_invariant (h : Invariant X) : Invariant (centre ν X) :=
  fun O σ τ he => congrArg (· - _) (h O σ τ he)

/-- Local readings of order one have small lateral averages. -/
theorem grows_small (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ X : C(Ω,ℝ), DependsOn X (box (M*s) : Set Site) → Invariant X → Grows ν B X →
      ∀ t : Fin 3, Small ν t s C X := by
  obtain ⟨C,hC,h⟩ := lateral_size hν (show 1 ≤ 2*B by omega) hM
  exact ⟨C,hC,h.mono fun s hs X h₁ h₂ h₃ t => .of_forall fun n =>
    hs _ ⟨centre_reads h₁,centre_invariant h₂,centre_mean ν X,centre_grows hB h₃⟩ t n⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
