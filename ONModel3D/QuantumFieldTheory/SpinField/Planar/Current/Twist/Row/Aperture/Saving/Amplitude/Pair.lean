module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Mean

/-! Apply the common-clock square bound at each pair of marks.
The forward accuracy is fixed after the reverse cost is known. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Threshold Qualification Bridge Scaling.Record
open IntegerCharge.Growth.History (State)
open scoped ENNReal Classical

variable {N j : ℕ} {ν : State} {V : Contact.Annulus} {L S r m ε U C : ℝ}

local notation "G" => freeGraph betaChi_pos.le (box N)

theorem reverse_of_pair (hν : IsFreeBoundaryState betaChi ν)
    (hU : 0 < U) (he : 0 < ε) (hLS : L ≤ S) (hl : L ≤ r)
    (hS : S ≤ V.a/2 * 2^j) (hd : 3*L/2 ≤ V.a/2 * 2^j)
    (ho : Contact.Occupation ν V U N j)
    (hp : ∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ Contact.region V j),
        penalty ν V N j S L r m x ≤ ENNReal.ofReal (ε / U * Contact.clock ν j))
    (hC : 0 < C)
    (hf : ∀ x y : Cell N, dist y.val x.val < L/2 → x.val ∈ Contact.region V j →
      y.val ∈ Contact.region V j → mean ν V N j x.val y.val
        (forward G (ball x.val L) x y) ≤
        ENNReal.ofReal (ε / (C / ε) * amplitude ν (2^j)^2))
    (hb : ∀ x y : Cell N, dist y.val x.val < L/2 → x.val ∈ Contact.region V j →
      y.val ∈ Contact.region V j → mean ν V N j x.val y.val
        (backward G (ball x.val L) (ball x.val S) (separated x.val r S m) x y) ≤
        ENNReal.ofReal (C * amplitude ν (2^j)^2)) :
    Contact.Reverse ν V N j S L ε :=
  reverse_of_mean hν hU he hLS hl hS hd ho hp fun x y h hx hy =>
    mean_common G measurable_separated he hC (hf x y h hx hy) (hb x y h hx hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
