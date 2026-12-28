module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

/-! Late returns to a shrinking neighborhood on a flat sequence.
The intermediate grid and the marked times are chosen on the
critical finite free graph, before any limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture

open NonGaussian Scaling.Record
open Scaling.Record.Axis (volumeWeight)
open Scaling.Thermal.Length.Newton.Contact (Roots)
open Chosen (Law)

variable {ν : Law} {u : ℕ → ℕ} {B : ℕ} {p A K M H : ℝ}

theorem late (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hM : 0 < M) (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j)
    (hB : 10 ≤ B) (hK : 0 < K) (ht : Contact.TimeBound ν B K)
    (hr : ∃ L T, 4 ≤ L ∧ 0 ≤ T ∧ Roots 0 T L)
    (V : Contact.Annulus) (hm : 20 ≤ V.a * 2^V.L)
    (hH : 0 < H) (hf : Contact.Flat ν u H) (hc : Contact.Concentrated ν u) :
    Contact.Late ν V u :=
  Late.of_excursion hν hp hA hg hM hw hB hK ht V hm hH hf hc
    (Excursion.small hν hp hA hg hM hw hB hK ht hr V hm hH hf hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture
