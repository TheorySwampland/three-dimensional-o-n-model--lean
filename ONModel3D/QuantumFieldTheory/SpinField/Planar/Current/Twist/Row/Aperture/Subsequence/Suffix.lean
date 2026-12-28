module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Plateau
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Restrict
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Gap

/-! A flat terminal sequence has a uniform deficit throughout each
fixed suffix. On such a suffix the spectral loss is positive at every
step, giving a strict axial power for every pair of integer radii.
The constants are independent of the suffix length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence

open Filter NonGaussian
open IntegerCharge.Growth.History (State)
open Scaling.Record
open Scaling.Record.Contact (Flat)
open Scaling.Record.Axis (volumeWeight)

variable {ν : State} {p A M H ε : ℝ} {u : ℕ → ℕ}

theorem suffix_gap (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hM : 0 < M) (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j)
    (hu : Tendsto u atTop atTop) (hH : 0 < H) (hf : Flat ν u H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ, ∀ᶠ n in atTop, ∀ i : ℕ, u n-L ≤ i → i ≤ u n →
      ε ≤ Charge.gap ν (2^i) := by
  obtain ⟨k,_,δ,hδ,he⟩ := Gap.step hν hp hA hg (M*(H*M)+1) (by positivity)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp he
  refine ⟨δ,hδ,fun L => ?_⟩
  filter_upwards [hu.eventually (eventually_ge_atTop (J+L)),hf (L+k)] with n hn hb i hi hi'
  have hs := hw (u n-(L+k)) (i-k) (by omega)
  have hx := (hw i (u n) hi').trans (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_left hs hH.le)) hM.le)
  rw [← mul_assoc H,← mul_assoc M] at hx
  apply le_of_not_gt
  intro ht
  exact (mul_lt_mul_of_pos_right (lt_add_one (M*(H*M))) (Axis.weight_pos hν (i-k))).not_ge
    ((hJ i (by omega) ht).trans hx)

theorem upper_of_suffix (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop) (hε : 0 < ε)
    (he : ∀ L : ℕ, ∀ᶠ n in atTop, ∀ i : ℕ, u n-L ≤ i → i ≤ u n →
      ε ≤ Charge.gap ν (2^i)) :
    ∃ τ C : ℝ, 0 < τ ∧ τ < 1/4 ∧ 0 < C ∧ ∀ L : ℕ, ∀ᶠ n in atTop,
      ∀ r R : ℕ, 2^(u n-L) ≤ r → r ≤ R → R ≤ 2^(u n) →
        boxSum ν R / boxSum ν r ≤ C * ((R : ℝ) / r)^(2-τ) := by
  obtain ⟨D,hD⟩ := StatisticalMechanics.PhaseDiagram.Decay.Planar.exists_loss hν
  obtain ⟨C,hC⟩ := hD.close
  obtain ⟨b,hb,hg⟩ := hD.gain ε hε
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hg
  let τ := min b (1/8)
  have hτ : 0 < τ := lt_min hb (by norm_num)
  have ht : τ < 1/4 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  refine ⟨τ,(2:ℝ)^(2*C+2*(2-τ)),hτ,ht,by positivity,fun L => ?_⟩
  filter_upwards [hu.eventually (eventually_ge_atTop (J+L)),he L] with n hn hd
  have hs (i j : ℕ) (hi : u n-L ≤ i) (hij : i ≤ j) (hj : j ≤ u n) :
      τ * ((j:ℝ)-i) ≤ D j - D i := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have hx : τ ≤ D (j+1) - D j :=
        (min_le_left ..).trans (hJ j (by omega) (hd j (by omega) (by omega)))
      rw [Nat.cast_succ]
      linarith only [hx,ih (by omega)]
  intro r R hr hrR hR
  have hr' := (one_le_pow₀ one_le_two).trans hr
  apply Axis.ratio_of_log hν (by linarith only [ht] : 0 ≤ 2-τ) (hr'.trans hrR) hr'
  have hx := hs _ _ (Nat.le_log_of_pow_le (by decide : 1 < 2) hr)
    ((Nat.log_mono_right hrR).trans (Nat.log_le_clog 2 R)) (Nat.clog_le_of_le_pow hR)
  unfold IntegerCharge.Growth.History.mass
  linarith only [hx,(abs_le.mp (hC (Nat.log 2 r))).1,(abs_le.mp (hC (Nat.clog 2 R))).2]

theorem axial (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hM : 0 < M) (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j)
    (hu : Tendsto u atTop atTop) (hH : 0 < H) (hf : Flat ν u H) :
    ∃ τ c : ℝ, 0 < τ ∧ τ < 1/4 ∧ 0 < c ∧ ∀ L : ℕ, ∀ᶠ n in atTop,
      ∀ r R : ℕ, 2^(u n-L) ≤ r → r ≤ R → R ≤ 2^(u n) →
        c * ((R : ℝ) / r)^(1+τ) * Threshold.axial ν R ≤ Threshold.axial ν r := by
  obtain ⟨ε,he,hd⟩ := suffix_gap hν hp hA hg hM hw hu hH hf
  obtain ⟨τ,C,hτ,ht,hC,h⟩ := upper_of_suffix hν hu he hd
  obtain ⟨r₀,c,_,_,hc,_,hx⟩ := Axis.restricted (2-τ) (by linarith only [hp] : 1 ≤ p) hA hC
  refine ⟨τ,c,hτ,ht,hc,fun L => ?_⟩
  have hz := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp
    ((tendsto_sub_atTop_nat L).comp hu)
  filter_upwards [hz.eventually (eventually_ge_atTop r₀),h L] with n hn hb r R hr hrR hR
  have ha := (hx (Qualification.regular hν) (hn.trans hr) hrR (hg R) (hg r)
    (hb r R hr hrR hR)).1
  rwa [show 3-(2-τ) = 1+τ by ring] at ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence
