module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Mean

/-! After choosing the two ordinary and auxiliary price constants,
make the split positive pair as small as needed on the flat sequence.
Only then shrink the inner exit radius. This order keeps the bound
uniform on each actual endpoint window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open Filter NonGaussian Bridge Scaling.Record StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude)
open IntegerCharge.Growth.History (State)
open Scaling.Record.Axis (volumeWeight)
open scoped ENNReal

variable {ν : State} {p A K : ℝ} {B : ℕ}

theorem estimate (hν : IsFreeBoundaryState betaChi ν) (hp : 3/2 < p) (hA : 0 < A)
    (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (hh : Contact.TimeBound ν B K)
    (hw : ∃ C > (0:ℝ), ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ C * volumeWeight ν j)
    (V : Contact.Annulus) (hm : 20 ≤ V.a * 2^V.L)
    (u : ℕ → ℕ) (M : ℝ) (hM : 0 < M) (hf : Contact.Flat ν u M) (hu : Tendsto u atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ x y : Cell N, dist y.val x.val < (2:ℝ)^(u n-q)/2 →
      x.val ∈ Contact.region V (u n) → y.val ∈ Contact.region V (u n) →
        mean ν V N (u n) x.val y.val (forward (freeGraph betaChi_pos.le (box N))
          (ball x.val ((2:ℝ)^(u n-q))) x y) ≤
        ENNReal.ofReal (ε * amplitude ν (2^(u n))^2) := by
  rw [StatisticalMechanics.free_unique hν free_at_chi] at hg hw hh hf ⊢
  obtain ⟨d,hd,hr⟩ := source hp hA hg hB hK hh hw V hM hf hu
  obtain ⟨C,hC,hc⟩ := pair_bound hp hA hg hw V.L
  have ha := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
  intro ε he
  have h := split_bound hp hA hg hw hM hf hu (by positivity : 0 < V.a/4)
    (V.A+V.a/2+1) (by positivity : 0 < ε*d^2/(60*C^2))
  obtain ⟨k,hk,hs⟩ := ((eventually_ge_atTop (V.L+1)).and h).exists
  filter_upwards [eventually_ge_atTop k,hr k] with q hq hr'
  filter_upwards [hu.eventually (eventually_ge_atTop (k+2)),hr',hs] with n hn hr'' hs'
  filter_upwards [hr''] with N hN x y hxy hx hy
  refine (Average.constant (by positivity : 0 ≤ ε * amplitude (XY.freeState betaChi) (2^(u n))^2) ?_).bound
  exact fun U hU W hW => point hm (by omega) (by omega) hq (by omega) hd hC hN
    (hc (u n) (by omega)) hs' hx hy (hxy.le.trans (half_le_self (by positivity))) hU hW

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
