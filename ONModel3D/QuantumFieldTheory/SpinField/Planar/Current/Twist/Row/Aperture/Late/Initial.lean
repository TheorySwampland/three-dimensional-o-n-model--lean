module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence.Adaptive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Small

/-! The radius for inspection of the visited prefix is fixed after the
cell scale. Flatness is used for the ordinary hit sum at that radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open Chosen (graph ends mark Law)
open scoped ENNReal Classical

open Scaling.Record.Axis (volumeWeight)
open Contact (clock)
variable {ν : Law} {p A M H K ε : ℝ} {B : ℕ} {u : ℕ → ℕ}

/-- The prefix contribution is small in the square of the macroscopic clock. -/
theorem initial (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hM : 0 < M) (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j)
    (hB : 10 ≤ B) (hK : 0 < K) (ht : Contact.TimeBound ν B K)
    (V : Annulus) (hH : 0 < H) (hf : Contact.Flat ν u H) (hc : Contact.Concentrated ν u)
    (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      ENNReal.ofReal (Contact.unit ν (u n)) * prior V (u n-l) (u n) N ≤
        ENNReal.ofReal (ε * clock ν (u n)^2) := by
  obtain ⟨D,hd⟩ := Subsequence.adaptive hν hp hA hg hM hw
  obtain ⟨δ,hδ,hs⟩ := Chosen.small_whole hν (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num) hd V he
  filter_upwards [Cover.small hν hp hA hg hB hK ht V hH hf hc hδ] with l hl
  filter_upwards [hl,hc.increasing.tendsto_atTop.eventually hs] with n hn hs'
  filter_upwards [hn,hs',eventually_ge_atTop ((V.C+2)*2^(u n))] with N hN hh hr
  rw [prior_eq _ hr]
  exact hh _ (tube_seen _ _ _) (tube_anti _ _ _) (fun _ _ h => h.1) (whole_tube hr hδ.le hN)

theorem initial_scaled (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hM : 0 < M) (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j)
    (hB : 10 ≤ B) (hK : 0 < K) (ht : Contact.TimeBound ν B K)
    (V : Annulus) (hH : 0 < H) (hf : Contact.Flat ν u H) (hc : Contact.Concentrated ν u)
    (k : ℕ) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      ENNReal.ofReal (Contact.unit ν (u n)) * prior V (u n-l) (u n) N ≤
        ENNReal.ofReal (ε * clock ν (u n) * clock ν (u n-k)) := by
  have hd := Chosen.boost_pos k
  filter_upwards [initial hν hp hA hg hM hw hB hK ht V hH hf hc (div_pos he hd)] with l hl
  filter_upwards [hl,hc.increasing.tendsto_atTop.eventually (eventually_ge_atTop k)] with n hn hnk
  filter_upwards [hn] with N hN
  refine hN.trans (ENNReal.ofReal_le_ofReal ?_)
  have hh := Chosen.clock_le hν (u n-k) k
  rw [Nat.sub_add_cancel hnk] at hh
  have hj := Contact.clock_pos hν (u n)
  calc
    _ = ε * clock ν (u n) * (clock ν (u n) / Chosen.boost k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀' hd).mpr hh) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
