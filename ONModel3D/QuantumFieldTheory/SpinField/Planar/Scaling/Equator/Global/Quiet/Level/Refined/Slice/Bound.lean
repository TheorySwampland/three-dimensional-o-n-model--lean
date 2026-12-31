module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Average.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay once for the variation of every local charge and once for
the uniform pointwise error. No choice of the charges must vary
measurably with latitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice

open Filter MeasureTheory Real Set
open Latitude (widths)
open scoped Topology

variable {w ε δ K a : ℝ} {f g : ℝ → ℝ}

theorem Paid.extend (a : Paid w ε δ K f) (hk : 0 ≤ K) (x : ℝ) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ r, g r ∈ Icc (0:ℝ) K) ∧
      ∀ᵐ r : ℝ, x ∈ Icc (49/100:ℝ) (52/100) → r ∈ Icc x (x+w) →
        r ∈ widths → |f r| ≤ ε + (g (r+δ)-g r) := by
  by_cases hx : x ∈ Icc (49/100:ℝ) (52/100)
  · obtain ⟨g,hg,hh,he⟩ := a x hx
    exact ⟨g,hg,hh,he.mono fun _ h _ => h⟩
  exact ⟨fun _ => 0,monotone_const,fun _ => ⟨le_rfl,hk⟩,.of_forall fun _ h => (hx h).elim⟩

theorem increment (hg : Monotone g) (hb : ∀ r, g r ∈ Icc (0:ℝ) K) (hd : 0 ≤ δ) :
    IntegrableOn (fun r => g (r+δ)-g r) widths ∧
      (∫ r in widths, g (r+δ)-g r) ≤ δ*K := by
  have hi {f : ℝ → ℝ} (h : Monotone f) : IntegrableOn f widths :=
    ((h.monotoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine ⟨(hi (f := fun r => g (r+δ)) (Corner.Average.mono_shift hg δ)).sub
    (hi (f := g) hg),?_⟩
  rw [widths,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num)]
  exact Corner.Average.interval_shift _ _ hg (fun r => (hb r).1) (fun r => (hb r).2) hd

theorem Paid.bounds (a : Paid w ε δ K f) (hw : 0 < w) (hw' : w ≤ 1) (he : 0 ≤ ε)
    (hd : 0 ≤ δ) (hk : 0 ≤ K) :
    ∃ g : ℝ → ℝ, IntegrableOn g widths ∧ (∫ r in widths, g r) ≤ 4*ε+4*δ*K/w ∧
      ∀ᵐ r : ℝ ∂volume.restrict widths, |f r| ≤ g r := by
  choose g hg hb ha using fun i => a.extend hk (left w i)
  let S := Finset.range (count w)
  let T (i : ℕ) (r : ℝ) := g i (r+δ) - g i r
  have hm (i : ℕ) : IntegrableOn (T i) widths := (increment (hg i) (hb i) hd).1
  have h₁ : IntegrableOn (fun _ => ε) widths := integrableOn_const measure_Ioo_lt_top.ne
  have h₂ : IntegrableOn (fun r => ∑ i ∈ S, T i r) widths := integrable_finsetSum _ fun i _ => hm i
  refine ⟨fun r => ε + ∑ i ∈ S, T i r,h₁.add h₂,?_,?_⟩
  · rw [integral_add h₁ h₂,integral_finsetSum _ (fun i _ => hm i)]
    refine add_le_add ?_ ((Finset.sum_le_sum (s := S) (fun i _ => (increment (hg i) (hb i) hd).2)).trans ?_)
    · rw [widths,setIntegral_const,Real.volume_real_Ioo,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) he
    unfold S
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
    refine (mul_le_mul_of_nonneg_right (count_le hw hw') (mul_nonneg hd hk)).trans ?_
    field_simp
    linarith only [mul_nonneg hd hk]
  filter_upwards [ae_restrict_mem (show MeasurableSet widths from measurableSet_Ioo),
    ae_restrict_of_ae (ae_all_iff.mpr ha)] with r hr hv
  obtain ⟨i,hi,hx,hy⟩ := cover hw hr
  exact (hv i hx hy hr).trans (add_le_add le_rfl (Finset.single_le_sum
    (f := fun i => T i r) (fun j _ => sub_nonneg.mpr (hg j (le_add_of_nonneg_right hd))) hi))

theorem region {f : ℝ × ℝ → ℝ} (a : ∀ θ ∈ Latitude.belt, Paid w ε δ K (fun r => f (θ,r)))
    (hw : 0 < w) (hw' : w ≤ 1) (he : 0 ≤ ε) (hd : 0 ≤ δ) (hk : 0 ≤ K) :
    Bow.Bounds (4*ε+4*δ*K/w) f := fun θ hθ => (a θ hθ).bounds hw hw' he hd hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice
