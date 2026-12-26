module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero.Leading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero.Real

/-! For small fourth moment, the relative loss of the leading
parameter is comparable to that moment with absolute constants. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero

open Scaling

theorem loss {μ : FieldLaw 2} (hm : FirstZero.RegularLaw μ) {A : FirstZero.Source}
    (ha : FirstZero.Valid A) (hlo : 1/2 ≤ (pairing μ (A 1) (A 0)).re)
    (hhi : (pairing μ (A 1) (A 0)).re ≤ 2)
    (hsmall : (fourPoint μ (fun _ => A 1) (fun _ => A 0)).re ≤ 1/8) :
    let M := (fourPoint μ (fun _ => A 1) (fun _ => A 0)).re
    let G := (pairing μ (A 1) (A 0)).re
    M/48 ≤ 1 - FirstZero.first μ A / G ∧ 1 - FirstZero.first μ A / G ≤ 2*M := by
  obtain ⟨d,hn,h0,h1,h2,hstep,hs⟩ := coeff hm ha
  have hb : 0 < (pairing μ (A 1) (A 0)).re := by linarith only [hlo]
  refine leading_loss hm ha hlo hhi ?_ hsmall ?_
  · linarith only [h2,hn 2]
  intro u hu
  obtain ⟨s,hsum,he⟩ := hs u ((half_pos hb).trans_le hu)
  rw [h1] at hstep
  have ht := bound hb hn h0 h1 hstep hu hsum
  rw [h2] at ht
  exact ⟨s,he,ht⟩

/-- With the negative window first, the source vector is ordered as `![g,f]`. -/
theorem loss_pair {μ : FieldLaw 2} (hm : FirstZero.RegularLaw μ)
    {f g : Critical.RealTest} (hf : Collision.Window f) (hg : Collision.Window g)
    (hlo : 1/2 ≤ (pairing μ f g).re) (hhi : (pairing μ f g).re ≤ 2)
    (hsmall : (fourPoint μ (fun _ => f) (fun _ => g)).re ≤ 1/8) :
    let M := (fourPoint μ (fun _ => f) (fun _ => g)).re
    let G := (pairing μ f g).re
    M/48 ≤ 1 - FirstZero.first μ ![g,f] / G ∧ 1 - FirstZero.first μ ![g,f] / G ≤ 2*M := by
  have ha : FirstZero.Valid ![g,f] := by
    intro i
    fin_cases i
    · exact hg
    · exact hf
  have he := loss hm ha
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at he
  exact he hlo hhi hsmall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero
