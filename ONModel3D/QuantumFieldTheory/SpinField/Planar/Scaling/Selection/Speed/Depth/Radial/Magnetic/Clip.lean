module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Pattern
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common weighted bound for the clipping errors of the actual word reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Clip

open Filter Asymptotics Reference Meet Meet.Reading Meet.Clipping Meet.Trajectory Meet.Green
open scoped Classical

variable {A : Type} {ι E : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {a : ι → ℝ} {B : Reading.Tests A E}
    {z z' : ι → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}
    {Λ : Reading.Exhaustion} {w : ℕ → ℕ → ℝ} {ω : ℕ → ℝ} {C : ℝ}
    {N : Letter.Pattern A → ℕ} {c : Letter.Pattern A → ℝ}

/-- A weighted bound on the finite prefix lengths gives one clipping
error estimate for every pattern at a visit. -/
theorem bias (ha : PositiveScale l a) (h : Reports l a (reports Λ Z₀ z') w)
    (H : ∀ s i, (reports Λ Z₀ z' s i).Control ω C)
    (hN : ∀ x : Letter.Pattern A, x.1 ⊆ Λ.box (N x)) (hc : ∀ x, 0 < c x)
    (hcw : ∀ k : ℕ, ∃ D ≥ (0 : ℝ), ∀ x, c x * (∑ n ∈ Finset.range (N x), |w k n| ^ k) ≤ D)
    (r : ℕ) :
    ∃ C' ≥ (0 : ℝ), ∀ᶠ s in l, ∀ x,
      |c x * (corrected (laws Z₀) H s 0 (B.word x.1 x.2) -
        Letter.frequency (z' s 0) x)| ≤ C' * a s ^ r := by
  let k := 2 * (r+1)
  obtain ⟨v, hv, hm⟩ := h.position ha (Position.fixed ha 0) (show 2 ≤ k by unfold k; omega)
  obtain ⟨D, hD, hweight⟩ := hcw k
  have hp : (fun s => v s ^ k) =O[l] fun s => a s ^ r := by
    have he := ((hv (1/2) (by norm_num)).pow k).congr_right (rate_pow a (1-1/2) k)
    have hr : (r : ℝ) ≤ (1-1/2) * k := by
      unfold k
      push_cast
      linarith
    exact he.trans ((rate_mono ha hr).trans (ha.exponent r (Eventually.of_forall fun _ => le_rfl)))
  obtain ⟨K, hK, hk⟩ := hp.exists_pos
  refine ⟨2 * 3^k * D * K, by positivity, ?_⟩
  filter_upwards [hm, hk.bound, ha.pos] with s hs ht has
  have hvk : v s ^ k ≤ K * a s ^ r := by
    simpa only [Real.norm_of_nonneg (pow_nonneg hs.1 k),
      Real.norm_of_nonneg (pow_nonneg has.le r)] using ht
  intro x
  let T := reports Λ Z₀ z' s 0
  let f := B.word x.1 x.2
  have hmom (n : ℕ) : (T.law (n+1)).moment k ≤ |w k n| ^ k * v s ^ k := by
    refine (hs.2 n).trans ((le_abs_self _).trans_eq ?_)
    rw [abs_pow, abs_mul, abs_of_nonneg hs.1, mul_pow]
  have hsum : c x * (∑ n ∈ Finset.range (N x), (T.law (n+1)).moment k) ≤ D * v s ^ k := by
    calc
      _ ≤ c x * (∑ n ∈ Finset.range (N x), |w k n| ^ k * v s ^ k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hmom n) (hc x).le
      _ = (c x * (∑ n ∈ Finset.range (N x), |w k n| ^ k)) * v s ^ k := by
        rw [← Finset.sum_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hweight x) (pow_nonneg hs.1 k)
  have hb : |corrected (laws Z₀) H s 0 f - Letter.frequency (z' s 0) x| ≤
      2 * 3^k * ∑ n ∈ Finset.range (N x), (T.law (n+1)).moment k := by
    have he := ((Z₀ s 0).visible (z' s 0) Λ (hN x) x.2).bias (H s 0) k
    rw [corrected, _root_.add_apply, show laws Z₀ s 0 f + (H s 0).correction f -
      Letter.frequency (z' s 0) x = (H s 0).correction f -
        (Letter.frequency (z' s 0) x - laws Z₀ s 0 f) by ring]
    exact he
  rw [abs_mul, abs_of_pos (hc x)]
  calc
    _ ≤ c x * (2 * 3^k * ∑ n ∈ Finset.range (N x), (T.law (n+1)).moment k) :=
      mul_le_mul_of_nonneg_left hb (hc x).le
    _ = 2 * 3^k * (c x * ∑ n ∈ Finset.range (N x), (T.law (n+1)).moment k) := by ring
    _ ≤ 2 * 3^k * (D * v s ^ k) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 2 * 3^k * (D * (K * a s ^ r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvk hD) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Clip
end
