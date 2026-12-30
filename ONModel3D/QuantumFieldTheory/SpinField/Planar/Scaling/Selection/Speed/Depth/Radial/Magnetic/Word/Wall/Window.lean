module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Probe
import Mathlib.Tactic.Linarith

/-! Transfer an eventual property at a physical wall to every marked
radius across a full multiple of the common depth. The rounding error
uses one extra unit of logarithmic time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall

open Critical NonGaussian MeasureTheory Network Filter Real
open Meet.Weight (actual)
open scoped Topology

variable {l : Filter ℕ} {w J : ℕ → ℝ} {ℓ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {R : Spacing} {U : Set (FieldLaw 2)}
    {s₀ : ℝ} {B : ℕ}

theorem depth_one (hw : Meet.PositiveScale l w) (hc : Common l w J) :
    ∀ᶠ n in l, (1:ℝ) ≤ actual w J n := by
  obtain ⟨ha,hb,_⟩ := Meet.Weight.separation hw hc.nonneg hc.room
  filter_upwards [(ha.trans hb).bound one_pos,hw.large] with n h h'
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  exact h'.trans ((le_abs_self _).trans h)

theorem depth_time (hw : Meet.PositiveScale l w) (hc : Common l w J)
    (hl : l ≤ atTop) (s₀ : ℝ) (hℓ : 0 < ℓ) (L : ℝ) :
    Tendsto (fun n => time s₀ ℓ n - L * actual w J n) l atTop := by
  refine tendsto_atTop_mono' l ?_ ((tendsto_time s₀ (half_pos hℓ)).mono_left hl)
  filter_upwards [hc.contains hw (P := fun _ => True) (.of_forall fun _ => trivial)
    (2*L/ℓ)] with n hn
  have h := hn.trans_le (Nat.cast_le.mpr (reach_le_index _ _))
  rw [div_mul_eq_mul_div,div_lt_iff₀ hℓ] at h
  unfold time
  linarith only [h]

theorem wall_window (hw : Meet.PositiveScale l w) (hc : Common l w J)
    (hl : l ≤ atTop) (hℓ : 0 < ℓ) (hB : 1 ≤ B)
    (hU : ∀ᶠ n in l, cell ν S p U s₀ ℓ n)
    {P : ℕ → Prop}
    (hP : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (Eliminate.sampleMesh R i) ∈ U → P i)
    (L : ℝ) :
    ∀ᶠ n in l, ∀ ρ : ℝ, exp (-(L * actual w J n)) ≤ ρ →
    ∀ k : ℕ, (B:ℝ)^k * ρ ≤ exp (L * actual w J n) →
      P (B^k * radius R (time s₀ ℓ n) ρ) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hP
  obtain ⟨K,hK⟩ := exists_nat_gt ((L+1)/ℓ)
  have hk : L+1 < ℓ * K := (div_lt_iff₀' hℓ).mp hK
  have ht := ((tendsto_exp_atTop.comp (depth_time hw hc hl s₀ hℓ L)).const_mul_atTop
    R.property).eventually_ge_atTop ((max 1 M : ℕ) : ℝ)
  filter_upwards [ht,hc.physical hw hℓ hU K,depth_one hw hc] with n hn hv h₁ ρ hρ k hρ'
  let i := radius R (time s₀ ℓ n) ρ
  have hi : max 1 M ≤ i := radius_ge hn hρ
  refine hM _ (((le_max_right _ _).trans hi).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hB))) ?_
  let r := Eliminate.sampleMesh R (B^k*i)
  have he : |-log r.val - time s₀ ℓ n| ≤ ℓ * (K * actual w J n : ℕ) := by
    refine (radius_time hB ((le_max_left _ _).trans hi) hρ hρ').trans ?_
    rw [Nat.cast_mul,← mul_assoc]
    exact (show L * actual w J n + 1 ≤ (L+1) * actual w J n by
      rw [add_mul,one_mul]; exact add_le_add le_rfl h₁).trans
        (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _))
  have hf := hv _ he
  rw [spacing_neg_log] at hf
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall
end
