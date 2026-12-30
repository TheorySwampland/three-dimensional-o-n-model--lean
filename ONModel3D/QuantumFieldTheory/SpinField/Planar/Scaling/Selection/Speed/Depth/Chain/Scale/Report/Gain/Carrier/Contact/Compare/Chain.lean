module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Moment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Along the scales of a chain all moments of the averaged readings in
their free boxes are at most a constant times the largest square mean at
the same or earlier scales. Rare events outside a box, seen with an
inner reading of bounded free mean, are the named input. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset MeasureTheory StatisticalMechanics NonGaussian
open Pinned (Sealed)
open Recovery.Layer.Band (Tree.combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem radius_width (b L j : ℕ) : 2*Chain.radius b L j+1 = (2*b+1)^j*(2*L+1) := by
  induction j with
  | zero => simp [Chain.radius]
  | succ j ih =>
    have h : 2*Chain.radius b L (j+1)+1 = (2*b+1)*(2*Chain.radius b L j+1) := by
      simp only [Chain.radius,Tree.combine,width]
      ring
    rw [h,ih,pow_succ]
    ring

/-- Several steps of a chain are one step of larger width. -/
theorem radius_combine (b L j t : ℕ) :
    Tree.combine (Chain.radius b 0 t) (Chain.radius b L j) = Chain.radius b L (j+t) := by
  have h₁ : 2*Tree.combine (Chain.radius b 0 t) (Chain.radius b L j)+1 =
      (2*Chain.radius b 0 t+1)*(2*Chain.radius b L j+1) := by
    simp only [Tree.combine,width]
    ring
  have h₂ := radius_width b L (j+t)
  rw [radius_width,radius_width] at h₁
  have h₃ : (2*b+1)^t*(2*0+1)*((2*b+1)^j*(2*L+1)) = (2*b+1)^(j+t)*(2*L+1) := by
    rw [pow_add]
    ring
  omega

/-- The bound does not depend on the last scale J. -/
theorem compare (hν : IsFreeBoundaryState betaChi ν) (hs : Sealed ν) {b : ℕ} (hb : 0 < b) (L k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (J : ℕ) (S : ℝ), 1 ≤ S → (∀ j ≤ J, height ν 2 (Chain.radius b L j) ≤ S) →
      ∀ j ≤ J, height ν k (Chain.radius b L j) ≤ C*S := by
  suffices h : ∀ k : ℕ, 4 ≤ k → ∃ C : ℝ, 1 ≤ C ∧ ∀ (J : ℕ) (S : ℝ), 1 ≤ S →
      (∀ j ≤ J, height ν 2 (Chain.radius b L j) ≤ S) → ∀ j ≤ J, height ν k (Chain.radius b L j) ≤ C*S by
    obtain ⟨C,hC,h₁⟩ := h (max k 4) (le_max_right _ _)
    exact ⟨C,hC,fun J S hS h₂ j hj => (height_mono ν (le_max_left _ _) _).trans (h₁ J S hS h₂ j hj)⟩
  intro k hk
  obtain ⟨C₀,hC₀,h₁⟩ := Pinned.spike hν hs (k := k) (by omega)
  have hrate : Tendsto (fun n : ℕ => C₀*((2*n+1:ℝ)^3*((2*n+1:ℝ)^k)⁻¹)) atTop (𝓝 0) := by
    have h₂ : Tendsto (fun n : ℕ => (2*(n:ℝ)+1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have h₃ := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (show k-3 ≠ 0 by omega)).comp h₂)).const_mul C₀
    rw [mul_zero] at h₃
    refine h₃.congr fun n => ?_
    have hn : (2*(n:ℝ)+1) ≠ 0 := by positivity
    have h₄ : (2*(n:ℝ)+1)^k = (2*(n:ℝ)+1)^3*(2*(n:ℝ)+1)^(k-3) := by
      rw [← pow_add]
      congr 1
      omega
    simp only [Function.comp_apply]
    rw [h₄]
    field_simp
  have hsmall : ∀ᶠ n : ℕ in atTop, C₀*((2*n+1:ℝ)^3*((2*n+1:ℝ)^k)⁻¹) ≤ (1/2)^(k+1) :=
    (hrate.eventually_lt_const (by positivity)).mono fun _ h => h.le
  obtain ⟨t,ht,⟨T,hT,h₂⟩,h₃⟩ := ((eventually_ge_atTop 1).and
    ((Chain.radius_top hb 0).eventually (h₁.and hsmall))).exists
  let n := Chain.radius b 0 t
  obtain ⟨A,hA,h₄⟩ := height_step hν (k := k) (n := n) (by omega) hT (C := C₀*((2*n+1:ℝ)^3*((2*n+1:ℝ)^k)⁻¹))
    (h₂.mono fun m hm D hD hd => by
      have h₅ := hm D hD (by rw [Pinned.cellLaw_eq]; exact hd)
      rw [Pinned.cellLaw_eq] at h₅
      exact h₅.trans_eq (by ring)) h₃
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp ((Chain.radius_top hb L).eventually h₄)
  let B := ∑ j ∈ range (j₀+t), height ν k (Chain.radius b L j)
  have hB : 0 ≤ B := sum_nonneg fun _ _ => lpNorm_nonneg
  refine ⟨A+B,by linarith only [hA,hB],fun J S hS h₅ j hj => ?_⟩
  obtain ⟨i,hi,hmax⟩ := (range (J+1)).exists_max_image (fun j => height ν k (Chain.radius b L j))
    ⟨0,mem_range.mpr (Nat.succ_pos J)⟩
  have hi' : i ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hi)
  refine (hmax j (mem_range.mpr (Nat.lt_succ_of_le hj))).trans ?_
  by_cases h₆ : i < j₀+t
  · have h₇ : height ν k (Chain.radius b L i) ≤ B :=
      single_le_sum (f := fun j => height ν k (Chain.radius b L j)) (fun _ _ => lpNorm_nonneg) (mem_range.mpr h₆)
    have h₈ : B ≤ (A+B)*S := by nlinarith only [hA,hB,hS]
    exact h₇.trans h₈
  · by_contra! h₇
    have hD : A*S ≤ height ν k (Chain.radius b L i) := by
      refine le_trans ?_ h₇.le
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by linarith only [hS])
    have he : Tree.combine n (Chain.radius b L (i-t)) = Chain.radius b L i := by
      rw [radius_combine]
      congr 1
      omega
    have h₈ := hj₀ (i-t) (by omega) (height ν k (Chain.radius b L i)) S hS hD
      (hmax (i-t) (mem_range.mpr (by omega))) (by rw [he]; exact h₅ i hi')
    rw [he] at h₈
    exact lt_irrefl _ h₈

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
