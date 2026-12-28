module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Axis

/-! The actual ratio of the two axial harmonics. To get strict decay
on a whole mass window it suffices to rule out long comparable stretches
strictly inside it. Both ends of a putative counterexample can be trimmed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Filter StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)
open scoped Topology

/-- Square root of the second harmonic divided by the ordinary correlation. -/
def relative (β : ℝ) (j : ℕ) : ℝ :=
  NonGaussian.Qualification.amplitude (XY.freeState β) (2^j) / axial (XY.freeState β) (2^j)

theorem relative_pos {β : ℝ} (hb : 0 < β) (j : ℕ) : 0 < relative β j := by
  apply div_pos _ (free_axial_pos hb _)
  apply Real.sqrt_pos.mpr
  let x : Site := Pi.single 0 ((2^j : ℕ) : ℤ)
  have hl := NonGaussian.Bridge.Arm.visitMoment_lower hb.le x 0
  have hp := NonGaussian.Bridge.Arm.spinTwoPoint_pos hb
  have ht := pos_of_mul_pos_left
    ((mul_pos (pow_pos (hp x) 2) (pow_pos (hp (0-x)) 2)).trans_le hl) (hp 0).le
  simpa only [NonGaussian.Bridge.Arm.visitMoment, NonGaussian.Charge.kernel,
    NonGaussian.Charge.axial, x, sq, div_mul_div_comm] using ht

def logRatio (β : ℝ) (j : ℕ) := Real.logb 2 (relative β j)

/-- The one-sided comparison of the two harmonic ratios at regular scales. -/
def Comparison (D M : ℝ) : Prop :=
  ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ, i ≤ j → (2 : ℝ)^j * m β ≤ D →
    logRatio β j ≤ logRatio β i + M

/-- The qualitative return obstruction is only needed when every fixed
enlargement is still within the mass window. The endpoints, lengths,
and temperatures are allowed to vary together. -/
def NoPlateau : Prop :=
  ∀ K > (0 : ℝ), ∀ (b : ℕ → ℝ) (i j : ℕ → ℕ),
    (∀ n, b n ∈ Set.Icc (betaChi / 2) betaChi) →
    Tendsto b atTop (𝓝[≤] betaChi) → Tendsto i atTop atTop →
    Tendsto (fun n => j n - i n) atTop atTop →
    Tendsto (fun n => (2 : ℝ)^(j n) * m (b n)) atTop (𝓝 0) →
    ∃ n u v : ℕ, i n ≤ u ∧ u + 10 ≤ v ∧ v ≤ j n ∧
      logRatio (b n) v + K < logRatio (b n) u

variable {D M : ℝ}

/-- Trim one third at either end of each long interval without a
factor-two drop. The middle third would contradict the return obstruction. -/
theorem Comparison.block (hc : Comparison D M) (hM : 0 ≤ M) (hp : NoPlateau) :
    ∃ k : ℕ, 0 < k ∧ ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i : ℕ,
      (2 : ℝ)^(i + k) * m β ≤ D → logRatio β (i+k) + 1 ≤ logRatio β i := by
  by_contra! h
  choose b hb a hw hbad using fun n : ℕ => h (3*(n+1)) (by omega)
  let i (n : ℕ) := a n + (n+1)
  let j (n : ℕ) := a n + 2*(n+1)
  have ho (n : ℕ) : b n ∈ Set.Ioc 0 betaChi := in_band (hb n)
  have hi : Tendsto i atTop atTop := tendsto_atTop_mono
    (show ∀ n, n ≤ i n by intro n; unfold i; omega) tendsto_id
  have hj : Tendsto (fun n => j n - i n) atTop atTop := tendsto_atTop_mono
    (show ∀ n, n ≤ j n - i n by intro n; unfold i j; omega) tendsto_id
  have ht : Tendsto b atTop (𝓝[≤] betaChi) := by
    refine tendsto_betaChi (D := D) ho
      ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp hi) fun n => ?_
    simpa only [Function.comp_apply, Nat.cast_pow, Nat.cast_two] using
      dyadic_mono (ho n) (show i n ≤ a n + 3*(n+1) by unfold i; omega) (hw n)
  have hz : Tendsto (fun n => (2 : ℝ)^(j n) * m (b n)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (2 : ℝ)^(n+1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun n => mul_nonneg (by positivity) (m_nonneg (ho n)))
      (fun n => ?_) (hpow.const_div_atTop D)
    rw [le_div_iff₀ (by positivity),mul_right_comm,← pow_add,
      show j n + (n+1) = a n + 3*(n+1) by unfold j; omega]
    exact hw n
  obtain ⟨n,u,v,hu,_,hv,hd⟩ := hp (2*M+1) (by positivity) b i j hb ht hi hj hz
  have hu' : a n ≤ u := by unfold i at hu; omega
  have hv' : v ≤ a n + 3*(n+1) := by unfold j at hv; omega
  have hu'' : u ≤ a n + 3*(n+1) := by omega
  linarith only [hd,hbad n,hc _ (hb n) _ _ hu' (dyadic_mono (ho n) hu'' (hw n)),
    hc _ (hb n) _ _ hv' (hw n)]

/-- Iterate the fixed loss inside one finite prefix, with at most one
incomplete block. The initial index need not be zero. -/
theorem Comparison.decay (hc : Comparison D M) (hM : 0 ≤ M) (hp : NoPlateau) :
    ∃ δ > (0 : ℝ), ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ, i ≤ j →
      (2 : ℝ)^j * m β ≤ D →
        δ * ((j : ℝ) - i) - (M + 1) ≤ logRatio β i - logRatio β j := by
  obtain ⟨k,hk,hs⟩ := hc.block hM hp
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨(k : ℝ)⁻¹,by positivity,fun β hb i j hij hw => ?_⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases le_or_gt (i+k) j with h|h
    · have hs' := hs β hb (j-k) (by rwa [Nat.sub_add_cancel (by omega)])
      rw [Nat.sub_add_cancel (by omega)] at hs'
      have ht := ih (j-k) (by omega) (by omega)
        (dyadic_mono (in_band hb) (Nat.sub_le ..) hw)
      rw [Nat.cast_sub (by omega)] at ht
      linarith only [ht,hs',inv_mul_cancel₀ hk'.ne']
    · have h' : (j : ℝ) - i ≤ k := sub_le_iff_le_add'.mpr (Nat.cast_le.mpr h.le |>.trans_eq
        (Nat.cast_add i k))
      have hl := mul_le_mul_of_nonneg_left h' (inv_pos.mpr hk').le
      rw [inv_mul_cancel₀ hk'.ne'] at hl
      linarith only [hl,hc β hb i j hij hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
