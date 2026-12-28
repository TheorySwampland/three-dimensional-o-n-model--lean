module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact

/-! Choose the common-hit experiment before specifying a split
estimate. The box factor may be selected from any cofinal family
after both margins have been fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.CommonHit

open Filter
open Newton.Contact (Roots)

variable {D K c : ℝ} {L : ℕ} {P : ℝ → ℝ → ℕ → Prop}

theorem of_density (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L)
    (hp : ∀ a A, 0 < a → ∃ᶠ B in atTop, P a A B) :
    ∃ h : CommonHit D, P h.a h.A h.B := by
  obtain ⟨C,J,a,A,M,ha,hM,hm⟩ := Newton.Contact.contact ht hd hc hL hK hr
  obtain ⟨B,hP,hB⟩ := ((hp a A ha).and_eventually (eventually_ge_atTop (L+8))).exists
  have hB' : 1 ≤ B := by omega
  obtain ⟨d,hd',hi⟩ := hd.interior_at hc hB'
  obtain ⟨p,hq⟩ := pow_unbounded_of_one_lt
    ((1 + 33 * (↑(4*B : ℕ) : ℝ)) / a) (show (1:ℝ) < 2 by norm_num)
  have hz := (div_le_iff₀' ha).mp hq.le
  let U := max M (max (Linear.price K (11*B)^2) ((3*((C:ℝ)+1))^3))
  have hM' : M ≤ U := le_max_left ..
  have hv : Linear.price K (11*B)^2 ≤ U := le_trans (le_max_left ..) (le_max_right ..)
  have hg : (3*((C:ℝ)+1))^3 ≤ U := le_trans (le_max_right ..) (le_max_right ..)
  have hs : 1 ≤ a*2^max J p :=
    le_trans (le_add_of_nonneg_right (by positivity)) (hz.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (le_max_right ..)) ha.le))
  have hdet := Record.Contact.detect (A := A) (D := D) hB' hs hg (by
    intro β hb j hj hw
    refine (hm β hb j (by omega) hw).frequently.mono fun N hN => ?_
    exact hN.trans (mul_le_mul_of_nonneg_right hM' (Record.Contact.mean_nonneg ..)))
  obtain ⟨h,h₁,h₂,h₃,_,_⟩ := Arrival.common hd hc hB' ha (hM.trans_le hM') hd' hdet
    (fun β hb i j hij hw => Linear.tests hK hL hB hr hi hv hz β hb i j (by omega) hw)
  exact ⟨h,by rwa [h₁,h₂,h₃]⟩

theorem exists_with (ht : Current.BoundedTwist) (hw : Wire.Input)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L)
    (hp : ∀ a A, 0 < a → ∃ᶠ B in atTop, P a A B) :
    ∃ h : CommonHit D, P h.a h.A h.B := by
  obtain ⟨c,hc,hd⟩ := hw.density D
  exact of_density ht hd hc hL hK hr hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.CommonHit
