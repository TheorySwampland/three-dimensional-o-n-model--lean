module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Dyadic

/-! After cancellation of the shared lowest mode, successive
normalized readings differ by a summable geometric sequence in the
wall dual norm. The lattice limit is taken at each fixed pair of
widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Selection.Threshold (Fiber)
open Detection.Positive (Window)
open Detection.Mixing (exists_gap)
open Stress.Fixed (prediction_smul)
variable {P : Fiber} {χ : P.Charge} {a M y : ℝ} {X : ℕ → ι → Wall.Observable}

def width (a : ℝ) (k : ℕ) : ℝ := a * (1/2 : ℝ) ^ k

theorem width_pos (ha : 0 < a) (k : ℕ) : 0 < width a k := by
  unfold width
  positivity

theorem width_succ (a : ℝ) (k : ℕ) : width a (k+1) = width a k / 2 := by
  unfold width
  rw [pow_succ]
  ring

theorem width_zero (a : ℝ) : Tendsto (width a) atTop (𝓝 0) := by
  unfold width
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).const_mul a

theorem width_summable (ha : 0 < a) {β : ℝ} (hβ : 0 < β) :
    Summable fun k : ℕ => width a k ^ β := by
  have hp : (0 : ℝ) < 1/2 := by norm_num
  have h := summable_geometric_of_lt_one (Real.rpow_pos_of_pos hp β).le
    (Real.rpow_lt_one hp.le (by norm_num) hβ)
  refine (h.mul_left (a ^ β)).congr fun k => ?_
  rw [width,Real.mul_rpow ha.le (pow_nonneg hp.le _),Real.rpow_pow_comm hp.le]

private theorem scaled_increment (X W : Wall.Observable) (ha : 0 < a)
    (d : ℝ) (σ : SpinConfiguration 2) :
    (a/2) ^ (-d) * X σ - a ^ (-d) * W σ =
      -(a ^ (-d)) * (W σ - 2 ^ d * X σ) := by
  rw [Real.div_rpow ha.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_eq_mul_inv,inv_inv]
  ring

theorem stable_width (q : Fin 3) (ht : Current.BoundedTwist) (hd : 0 ≤ P.bottom χ)
    (ha : 0 < a) (hc : 0 < C) (hn : Tendsto N l atTop)
    (hX : ∀ᶠ k in atTop, Window l N (X k) (width a k) (P.bottom χ) C)
    (h : ∀ᶠ k in atTop, Matches P χ l N (X (k+1)) (X k) (width a k) M)
    (hs : 0 < s) (hy : 32 * s ≤ y) :
    Stable l atTop N (translated q N (width a) (P.bottom χ) X) (P.bottom χ) s y := by
  obtain ⟨α,hg⟩ := exists_gap P χ
  obtain ⟨B,hB,hb⟩ := increment_window P χ hg (M := M) ht hn hc
  obtain ⟨D,hD,hf⟩ := Detection.Positive.full (l := l) (N := N) ht (hd.trans hg.strict.le) hB
  have hr := remote q hc hn (width_zero a) (hX.mono fun k hk => ⟨width_pos ha k,hk⟩)
  have hy' : 0 < y := by linarith
  have hu := (width_summable ha (sub_pos.mpr hg.strict)).mul_left (D * s ^ (-α))
  refine stable_of_summable ht hn hs hy' _ hu ?_
  have ht' : Tendsto (fun k : ℕ => k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  filter_upwards [hX,ht'.eventually hX,h,(width_zero a).eventually_le_const
    (by positivity : 0 < s/16),eventually_curry_iff.mp (hr.place_lower hn hy')]
    with k hk hk' he hw hp
  rw [width_succ] at hk'
  have h₀ := width_pos ha k
  have h₁ := hf h₀ (show 16 * width a k ≤ s by linarith only [hw]) hn (hb h₀ hk' hk he)
  filter_upwards [h₁,hp,hn.eventually (eventually_gt_atTop 0)] with j hj hj' hn'
  let d := P.bottom χ
  let A := increment d (X (k+1)) (X k) j
  let Z : Observable := (-(width a k ^ (-d))) • ⇑A
  let x := position q N y k j
  have h₂ : 16 * (⌊s * N j⌋₊ : ℝ) < ‖x‖ := by
    have hl := Nat.floor_le (show 0 ≤ s * N j by positivity)
    have hv := mul_lt_mul_of_pos_right (show 16 * s < 3 / 4 * y by linarith)
      (show 0 < (N j : ℝ) by positivity)
    change 3 / 4 * y * (N j : ℝ) ≤ ‖x‖ at hj'
    linarith only [hl,hv,hj']
  refine ⟨x,Z,h₂,(IsBoundedObservable.of_continuous A.continuous).smul _,
    fun _ _ e => congrArg (-(width a k ^ (-d)) * ·) (hj.1 e),fun σ => ?_,?_⟩
  · change width a (k+1) ^ (-d) * X (k+1) j (shift x σ) -
      width a k ^ (-d) * X k j (shift x σ) =
      -(width a k ^ (-d)) * (X k j (shift x σ) - 2 ^ d * X (k+1) j (shift x σ))
    rw [width_succ]
    exact scaled_increment _ _ h₀ _ _
  · unfold Z
    rw [prediction_smul,abs_neg,abs_of_pos (Real.rpow_pos_of_pos h₀ _)]
    refine (mul_le_mul_of_nonneg_left hj.2 (by positivity)).trans_eq ?_
    change width a k ^ (-d) * (D * (width a k / s) ^ α) =
      D * s ^ (-α) * width a k ^ (α - d)
    rw [Real.div_rpow h₀.le hs.le,Real.rpow_sub h₀,Real.rpow_neg h₀.le,Real.rpow_neg hs.le]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
