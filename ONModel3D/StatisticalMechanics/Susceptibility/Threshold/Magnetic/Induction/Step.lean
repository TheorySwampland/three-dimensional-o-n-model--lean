module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Induction.Budget
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Induction.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Saving

/-! One induction step. The bounded part is estimated after normalization
to the unit ball. The displacement error uses the mirror at half the radius.
The sparse average retains the magnetic weight at the enlarged support. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Induction

open MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed (Observable)
open Planar.Stress.Fixed.Shell (mirror mirror_smul)
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Construction.Displacement.Odd
  (count count_pos width level level_pos tail sparse quota quota_pos low_le radius_bound)
open Planar.Scaling
open Direction (Growth weight_nonneg)

variable {β A G M C : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X : Observable} {d r s b : ℕ}

theorem low (hM : 0 < M) (hX : Test r X)
    (hb : ∀ Y, Test r Y → (∀ σ, |Y σ| ≤ 1) →
      mirror ν Y s ≤ A * Direction.weight ν true r s * (1 / (4 * count d ^ 2))) :
    mirror ν (X - tail (level d M) X) s ≤ A * Direction.weight ν true r s * M / 4 := by
  let L := level d M
  have hL : 0 < L := level_pos d hM
  have hl := hX.sub (hX.high L)
  have hh := hb _ (hl.smul L⁻¹) (fun σ => by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hL),inv_mul_le_iff₀ hL,mul_one]
    exact low_le hL.le X σ)
  rw [mirror_smul,abs_of_pos (inv_pos.mpr hL),inv_mul_le_iff₀ hL] at hh
  refine hh.trans_eq ?_
  have hp := count_pos d
  unfold L level
  field_simp

theorem step [NonGaussian.IsBoundaryPhase β] (hν : Thermal.Detect.Row β ν)
    (hg : Growth ν G) (hA : 0 < A) (hC : 0 < C) (hc : Thermal.Detect.Displacement.Odd.Price β r C)
    (hr : 0 < r) (hd : Odd.Small 2 C d)
    (hw : G * (width d:ℝ)^(7/4:ℝ) ≤ (width d:ℝ)^2) (hb : 8 * width d ≤ b)
    (ht : 4 * (3 * rate * width d) * (G * (3:ℝ)^(7/4:ℝ)) ≤ b) (hs : b*r ≤ s)
    (hl : ∀ Y, Test r Y → (∀ σ, |Y σ| ≤ 1) →
      mirror ν Y s ≤ A * Direction.weight ν true r s * (1 / (4 * count d ^ 2)))
    (hhalf : Control β ν A r (s/2))
    (hlarge : Control β ν A (width d*r) s) : Control β ν A r s := by
  intro X M hX hM hm
  have hd' := radius_bound d r
  have hs' : 8 * (width d*r) ≤ s := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right r hb).trans hs
  let L := level d M
  let Y := tail L X
  let Z := sparse d r Y
  have hY : Test r Y := hX.high L
  have hZ : Test (width d*r) Z := hY.sparse hν d
  have h₁ := low hM hX hl
  have h₂ : mirror ν (Y-Z) s ≤ A * Direction.weight ν true r s * M / 4 := by
    have h₀ := hhalf Y M hY hM ((Thermal.Detect.Displacement.Odd.Test.high_moment hX.base L).trans hm)
    have hp := rate_pos
    exact (Thermal.Detect.Displacement.Odd.sparse_error hν hY.base hr hs').trans
      ((mul_le_mul_of_nonneg_left h₀ (by positivity)).trans
        (half hg hA.le hM.le (by omega) ht hs))
  have h₃ : mirror ν Z s ≤ A * Direction.weight ν true r s * M / 4 :=
    (hlarge Z _ hZ (quota_pos d 2 hM)
      (Thermal.Detect.Displacement.Odd.sparse_moment hν hC hc hr hX.base hM hm hd)).trans
      (wide hν.free hg hr hA.le hM.le hw)
  have hX' : InBox ν s X := (hX.base.local _).enlarge (by omega)
  have hY' : InBox ν s Y := (hY.base.local _).enlarge (by omega)
  have hZ' : InBox ν s Z := (hZ.base.local _).enlarge (by omega)
  have he : X = (X - Y) + ((Y - Z) + Z) := by abel
  nth_rw 1 [he]
  refine (Thermal.Detect.Displacement.add_le hν (hX'.sub hY') ((hY'.sub hZ').add hZ')).trans ?_
  have hh := Thermal.Detect.Displacement.add_le hν (hY'.sub hZ') hZ'
  have h₀ := mul_nonneg (mul_nonneg hA.le (weight_nonneg ν true r s)) hM.le
  change mirror ν (X - Y) s ≤ _ at h₁
  linarith only [h₀,h₁,h₂,h₃,hh]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Induction
