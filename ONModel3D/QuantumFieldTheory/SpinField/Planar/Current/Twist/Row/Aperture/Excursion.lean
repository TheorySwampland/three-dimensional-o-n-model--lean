module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Excursion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Witness

/-! Two nearby time marks with a macroscopic excursion between them
have negligible weight on the flat sequence. The comparison uses
the critical free graph at every intermediate scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open Filter NonGaussian Scaling.Record
open Scaling.Record.Axis (volumeWeight)
open Scaling.Thermal.Length.Newton.Contact (Roots)
open Chosen (Law)
open scoped ENNReal

variable {ν : Law} {u : ℕ → ℕ} {B : ℕ} {p A K M H : ℝ}

theorem small (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hM : 0 < M) (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j)
    (hB : 10 ≤ B) (hK : 0 < K) (ht : Contact.TimeBound ν B K)
    (hr : ∃ L T, 4 ≤ L ∧ 0 ≤ T ∧ Roots 0 T L)
    (V : Contact.Annulus) (_hm : 20 ≤ V.a * 2^V.L)
    (hH : 0 < H) (hf : Contact.Flat ν u H) (hc : Contact.Concentrated ν u)
    (l : ℕ) {h ε : ℝ} (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      mass ν V N (u n) (2*(2:ℝ)^(u n-k)) (h*2^(u n-l)) ≤
        ENNReal.ofReal (ε * Contact.clock ν (u n) * Contact.clock ν (u n-k)) :=
  small_of_point hν V hH hf hc.increasing.tendsto_atTop l h
    (point hν hp hA hg hM hw hB hK ht hr V l hh) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
