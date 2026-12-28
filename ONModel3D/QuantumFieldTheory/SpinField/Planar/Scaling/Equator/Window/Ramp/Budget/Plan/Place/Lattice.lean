module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Limit
import Mathlib.Tactic.Linarith

/-! Only a comparison with Gaussian readings temporarily withheld
is needed on the full lattice. The initial white table is empty and
the original event test supplies the exceptional branch. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve

open Filter Finset StatisticalMechanics MeasureTheory Scale Grid
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Shell.Fisher (factor)

variable {ν : State} {α C B E C' γ : ℝ} {J : ℕ} {d : Rate}

private theorem tail_bound {N : ℝ} (hn : 343 ≤ N) (hd : d.C ≤ N) :
    d.C * N^d.α + 6 ≤ N^10 := by
  have ht : 1 ≤ N := by linarith only [hn]
  have h₁ : d.C * N^d.α ≤ N^2 := by
    rw [sq]
    exact mul_le_mul hd (Real.rpow_le_self_of_one_le ht d.small)
      (Real.rpow_nonneg (zero_le_one.trans ht) _) (zero_le_one.trans ht)
  have h₂ : 343*N^2 ≤ N^10 :=
    (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans
      ((pow_succ' N 2).symm.trans_le (pow_le_pow_right₀ ht (by norm_num)))
  linarith only [h₁,h₂,one_le_pow₀ (n := 2) ht]

theorem raw_of_withheld (h : Growth ν α C) (a : Reserve α J)
    (b : Bridge.Calibration ν E C' γ)
    (hh : 0 < step J) (hs : step J ≤ margin α / 16384) (hκ : 4*d.α ≤ tolerance α)
    (hB : 1 ≤ B) (hF : 500*4*factor E C' γ*C ≤ B)
    (hq : ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} {c : Site} {D : Finset Site}
      (t : Grid ν R N) (g : Gap c R D),
      let W := t.W g D
      let V := D ∪ W ∪ g.P
      t.Matches a C i → 1/g.width ≤ N^t.β → N^(4*d.p) ≤ R →
      (∀ e : Set Channel.Field, (∫ σ in e, max (increment ν D g.P W σ) 0
        ∂ν.toMeasure) ≤ N^10 * Real.sqrt (ν.toMeasure.real e)) →
      1 ≤ B → t.Prepared 4 B →
      ∀ Z : ℝ, 0 ≤ Z → 2*Z/boxSum ν R ≤ 4*whitePrice ν t.α R t.r →
        ∀ s ∈ Set.Icc (0:ℝ) 1, (t.panel W s).Fits W Z → ∀ q : t.Visit (t.U g D),
          q.Withheld W ν (boxSum ν R) V D g.P ⟨∅,fun _ => 0⟩ (t.panel W s) B) :
    a.raw h.free C d := by
  have hf : step J ≤ tolerance α := by
    unfold tolerance separation
    linarith only [hs,hh]
  apply a.raw_of_inductive h hh hf hκ (by norm_num : (0:ℝ) ≤ 4) (zero_le_one.trans hB)
  filter_upwards [hq,eventually_ge_atTop d.C] with N he hc
  intro R i c D t g hm hw hr ht p
  let W := t.W g D
  let V := D ∪ W ∪ g.P
  let Y₀ : Panel := ⟨∅,fun _ => 0⟩
  let Z := 2 * precision t.α ν R t.r
  have hz : 0 ≤ Z := mul_nonneg zero_le_two
    (precision_pos h.free _ t.resolution.inner t.outer).le
  have hu : 2*Z/boxSum ν R ≤ 4*whitePrice ν t.α R t.r := by
    have hd : precision t.α ν R t.r / boxSum ν R ≤ whitePrice ν t.α R t.r := by
      simpa only [one_mul] using t.precision_bound (F := 1) (r := R) (by rw [one_mul])
    unfold Z
    rw [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hd (by norm_num)
  have hy : ∀ s ∈ Set.Icc (0:ℝ) 1, (t.panel W s).Fits W Z :=
    fun _ hs => t.tight_fits W hs le_rfl
  have h₀ : Y₀.Fits V Z := ⟨empty_subset _,fun _ hx => (notMem_empty _ hx).elim⟩
  have hq' := he t g hm hw hr (fun e => (ht e).trans (mul_le_mul_of_nonneg_right
    (tail_bound p.large hc) (Real.sqrt_nonneg _))) hB p Z hz hu
  have h' := t.inductive_full b p (by rw [hm.steps,hm.growth]; exact hs)
    (by rw [hm.constant]; exact hF) (g.middle_inner.mono_right Geometry.region_middle)
    (subset_union_right.trans subset_union_left : W ⊆ V) (boxSum_pos h.free R) hz hu h₀ hy
    (fun s h => hq' s h (hy s h))
  have hv : V = D ∪ g.P ∪ t.W g D := by unfold V W; ac_rfl
  rw [hv,show Y₀.read = ∅ by simp [Y₀,Panel.read],union_empty] at h'
  exact h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve
