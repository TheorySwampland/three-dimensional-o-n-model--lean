module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window

/-! The reverse estimate is uniform in the initial exit radius.
Only the ordinary growth and the one-sided charge volume comparison
are used. The constants precede the choice of inner radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse

open Filter NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (free_at_chi betaChi_pos)
open NonGaussian.Qualification (amplitude)
open IntegerCharge.Growth.History (State)
open Scaling.Record.Axis (volumeWeight)
open scoped ENNReal

variable {ν : State} {p A : ℝ}

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hp : 3/2 < p) (hA : 0 < A)
    (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hw : ∃ C > (0:ℝ), ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ C * volumeWeight ν j)
    (V : Contact.Annulus) (hm : 20 ≤ V.a * 2^V.L) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ l : ℕ in atTop, ∀ τ : ℝ, 0 < τ → ∃ C > (0:ℝ),
    ∀ᶠ q : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ x y : Cell N, dist y.val x.val < (2:ℝ)^(j-q)/2 →
      x.val ∈ Contact.region V j → y.val ∈ Contact.region V j →
        mean ν V N j x.val y.val (backward (freeGraph betaChi_pos.le (box N))
          (ball x.val ((2:ℝ)^(j-q))) (ball x.val ((2:ℝ)^(j-k)/4))
          (separated x.val ((2:ℝ)^(j-l)) ((2:ℝ)^(j-k)/4) (τ * Contact.clock ν j)) x y) ≤
        ENNReal.ofReal (C * amplitude ν (2^j)^2) := by
  rw [StatisticalMechanics.free_unique hν free_at_chi] at hg hw ⊢
  obtain ⟨D,hD,hd⟩ := Forward.pair_bound hp hA hg hw V.L
  filter_upwards [eventually_ge_atTop V.L] with k hk
  filter_upwards [eventually_ge_atTop (k+2)] with l hl τ ht
  obtain ⟨d,C,hC,hc⟩ := Forward.local_charges hp hA hg hw V l
  obtain ⟨F,hF,hf⟩ := Window.fixed hp hA hg d
  have he : 0 < 2*F^2 := mul_pos two_pos (sq_pos_of_pos (zero_lt_one.trans_le hF))
  refine ⟨constant D C (2*F^2) τ,constant_pos hD hC he ht,?_⟩
  filter_upwards [eventually_ge_atTop (l+2)] with q hq
  filter_upwards [eventually_ge_atTop (max q d),hc] with j hj hc'
  obtain ⟨hqj,hdj⟩ := max_le_iff.mp hj
  have hl' := Forward.fourth hl (show l ≤ j by omega)
  have hq' := Forward.fourth hq hqj
  have hS : (2:ℝ)^(j-k)/4 ≤ 2^(j-V.L) :=
    (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans
      (pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_left hk j))
  have hs := hS.trans (pow_le_pow_right₀ one_le_two (Nat.sub_le ..))
  filter_upwards [hc'] with N hN x y hy hx _
  have hy' := hy.le.trans (half_le_self (by positivity))
  have hys := hy'.trans (hq'.trans ((div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans hl'))
  have hh := hN x y hx _ _ hq' hl' hs hy'
  obtain ⟨ha,hb⟩ := hf j hdj V N x.val y.val
  exact weighted hm (by omega) hD hC ht hS hys (hd j (by omega)) hh
    (fun i a => ⟨he.le,ha i a⟩) ⟨he.le,hb⟩

theorem estimate (hν : IsFreeBoundaryState betaChi ν) (hp : 3/2 < p) (hA : 0 < A)
    (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hw : ∃ C > (0:ℝ), ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ C * volumeWeight ν j)
    (V : Contact.Annulus) (hm : 20 ≤ V.a * 2^V.L) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ l : ℕ in atTop, ∀ τ : ℝ, 0 < τ → ∃ C > (0:ℝ),
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ x y : Cell N, dist y.val x.val < (2:ℝ)^(u n-q)/2 →
      x.val ∈ Contact.region V (u n) → y.val ∈ Contact.region V (u n) →
        mean ν V N (u n) x.val y.val (backward (freeGraph betaChi_pos.le (box N))
          (ball x.val ((2:ℝ)^(u n-q))) (ball x.val ((2:ℝ)^(u n-k)/4))
          (separated x.val ((2:ℝ)^(u n-l)) ((2:ℝ)^(u n-k)/4) (τ * Contact.clock ν (u n))) x y) ≤
        ENNReal.ofReal (C * amplitude ν (2^(u n))^2) := by
  filter_upwards [uniform hν hp hA hg hw V hm] with k hk
  filter_upwards [hk] with l hl τ ht
  obtain ⟨C,hC,h⟩ := hl τ ht
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with q hq
  exact hu.eventually hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse
end
