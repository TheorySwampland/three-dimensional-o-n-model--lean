module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Gap

/-! One-sided comparison of the actual charge weights. A large
terminal deficit pays for every preceding radius. At a small
deficit, step back a fixed distance. The intermediate weights cost
at most the volume ratio on that step, by axial monotonicity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence

open Filter NonGaussian
open IntegerCharge.Growth.History (State)
open Scaling.Record.Axis (volumeWeight)
open Scaling.Record.Contact (TimeBound weight_shift)

variable {ν : State} {p A K : ℝ} {B : ℕ}

private theorem initial (hν : IsFreeBoundaryState betaChi ν) (J : ℕ) :
    ∃ C : ℝ, ∀ i j : ℕ, i ≤ j → j ≤ J → volumeWeight ν i ≤ C * volumeWeight ν j := by
  let S := Finset.Iic J ×ˢ Finset.Iic J
  let f (a : ℕ × ℕ) := volumeWeight ν a.1 / volumeWeight ν a.2
  obtain ⟨a,_,ha⟩ := S.exists_max_image f ⟨(J,J),by simp [S]⟩
  refine ⟨f a,fun i j hij hj => (div_le_iff₀ (Scaling.Record.Axis.weight_pos hν j)).mp ?_⟩
  exact ha (i,j) (Finset.mem_product.mpr
    ⟨Finset.mem_Iic.mpr (hij.trans hj),Finset.mem_Iic.mpr hj⟩)

/-- Uniform comparison on all pairs of dyadic radii, without
assuming a deficit bound or a contact exclusion. -/
theorem uniform (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K) :
    ∃ M : ℝ, 0 < M ∧ ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j := by
  obtain ⟨k,hk,ε,hε,hs⟩ := Gap.step hν hp hA hg 1 one_pos
  obtain ⟨D,hD,hd⟩ := comparison hν (by linarith only [hp]) hA hg hB hK hh hε
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hs.and hd)
  obtain ⟨C,hC⟩ := initial hν J
  let M := max D (max C (((2:ℝ)^k)^3))
  have hM : 0 < M := hD.trans_le (le_max_left ..)
  refine ⟨M,hM,fun i j => ?_⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hij
    have hm {A : ℝ} (ha : A ≤ M) := mul_le_mul_of_nonneg_right ha (Scaling.Record.Axis.weight_pos hν j).le
    rcases le_or_gt j J with hj | hj
    · exact (hC i j hij hj).trans (hm ((le_max_left ..).trans (le_max_right ..)))
    obtain ⟨hs',hd'⟩ := hJ j hj.le
    rcases le_or_gt ε (Charge.gap ν (2^j)) with he | he
    · exact (hd' he i hij).trans (hm (le_max_left ..))
    have hw := hs' he
    rw [one_mul] at hw
    rcases le_or_gt i (j-k) with hi | hi
    · exact (ih (j-k) (by omega) hi).trans (mul_le_mul_of_nonneg_left hw hM.le)
    have ht := weight_shift hν (j-k) (i-(j-k))
    rw [Nat.add_sub_of_le hi.le] at ht
    have hb : ((2:ℝ)^(i-(j-k)))^3 ≤ M :=
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega : i-(j-k) ≤ k)) 3).trans
        ((le_max_right ..).trans (le_max_right ..))
    exact ht.trans (mul_le_mul hb hw (Scaling.Record.Axis.weight_pos hν _).le hM.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence
