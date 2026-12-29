module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Hit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Three
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Hit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Axial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Keep the dependence on the endpoint distance in the three-site
bound. The repeated insertion uses at most six powers of the inverse
margin, and the tested bridge gains a full power of the scale gap. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Guard

open Filter
open scoped Topology InnerProductSpace

open NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Scaling.Record
open Contact (Annulus unit window)
open Qualification (amplitude)
open scoped ENNReal Classical

open Critical (slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)
open Length (ends)

private theorem charge_bound (h : Bounds) :
    ∃ C > (0:ℝ), ∀ V : Annulus, 20 ≤ V.a * 2^V.L →
      ∀ b : Length.Band, ∀ j ≥ V.L, (2:ℝ)^j * m b ≤ 1 →
      ∀ N, Occupation b V (C * ((2:ℝ)^V.L)^6) N j := by
  have hg : Reheat.Growth h.η h.C⁻¹ h.C := by
    intro β hb r t hr hrt hmt
    obtain ⟨hl,hu,_⟩ := h.powers β hb r t hr hrt hmt
    have hp := Length.positive (Length.in_band hb) r
    exact ⟨(le_div_iff₀ hp).mp hl,(div_le_iff₀ hp).mp hu⟩
  obtain ⟨F,hF,hf⟩ := charge hg (inv_pos.mpr h.hC) h.hη h.hη'
  obtain ⟨Z,hZ,hz⟩ := Ratio.control (by norm_num : 0 ≤ (23:ℝ)/8) (by norm_num)
  have h₁ := zero_lt_one.trans_le hF
  have h₂ := zero_lt_one.trans_le hZ
  have h₃ := slidingConstant_pos
  have hc := h.hc
  let C := Z * slidingConstant / h.c * F
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun V hm b j hj hw N x => ?_⟩
  let U := C * ((2:ℝ)^V.L)^6
  have hu (x y z : Site) (hy : (2:ℝ)^(j-V.L) ≤ ‖y-x‖)
      (hz' : (2:ℝ)^(j-V.L) ≤ ‖z-x‖) :
      fourPoint (XY.freeState b) y z x x ≤ U * leg b j * g b j := by
    have hν := Length.Return.Active.band b
    rw [fourPoint_swap]
    refine (Ratio.Mark.one_leg hν hZ (hz b b.property) (le_refl (j-V.L))
      (x := x) (u := y) (v := z) (by rw [dist_comm,dist_eq_norm]; simpa using hy)
      (by rw [dist_comm,dist_eq_norm]; simpa using hz')).trans ?_
    have hp : 0 < g b j := hν.axial_pos _
    have ht : ((2:ℝ)^V.L)^(23/8:ℝ) ≤ ((2:ℝ)^V.L)^3 := by
      rw [← Real.rpow_natCast _ 3]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by norm_num)
    have hh := (hf b j hw V.L hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht h₁.le) (leg_pos (in_band b.property).1 j).le)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (density h.density hc hw hj) (by positivity))
      hh (hν.width_pos _ _).le (by positivity)).trans_eq (by unfold U C; ring)
  let E := ends (V.a/2) (V.A+V.a/2) j x
  have he : E ⊆ window j := Finset.filter_subset _ _
  have hp := (in_band b.property).1
  have hx : 0 < Threshold.axial (XY.freeState b) (2^j) := free_axial_pos hp _
  have hy := leg_pos hp j
  have ht := unit_pos b j
  have hv : 0 < ((window j).card : ℝ) := pos_of_mul_pos_left (inv_pos.mp ht) hx.le
  have hh (e : Site × Site) (he : e ∈ E) :
      insertion b N e x ≤ U * leg b j * Threshold.axial (XY.freeState b) (2^j) := by
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp he
    have hs := Record.Contact.inside_scale hm (Nat.sub_add_cancel hj).le
    exact (insertion_le ..).trans (hu x _ _ (hs.trans h₁.1) (hs.trans h₂.1))
  change (marked b N j x).read (fun u => u.1 ∈ E) ≤ U * leg b j
  rw [marked_read b x he]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ hh) ht.le).trans ?_
  rw [nsmul_eq_mul,unit,inv_mul_le_iff₀ (mul_pos hv hx)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card he))
    (by unfold U; positivity)).trans_eq (by ring)

private theorem fall (h : Bounds) (b : Length.Band) {i j : ℕ} (hi : i ≤ j)
    (hw : (2:ℝ)^j * m b ≤ 1) :
    (2:ℝ)^(j-i) * amplitude (XY.freeState b) (2^j) ≤
      (h.C * (pointDecayConstant * h.C / h.c)) * amplitude (XY.freeState b) (2^i) := by
  have hb := Length.Return.Active.band b
  have hc := h.hc
  have hC := h.hC
  have hd := pointDecayConstant_pos
  have ht := (h.powers.second hC h.density hc b.property
    (one_le_pow₀ one_le_two) (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi)
      (by simpa using hw)).1
  push_cast at ht
  rw [show (2:ℝ)^j / 2^i = 2^(j-i) by rw [pow_sub₀ _ two_ne_zero hi,div_eq_mul_inv],inv_mul_le_iff₀ (by positivity),
    ← mul_div_assoc,le_div_iff₀ (hb.amplitude_pos _)] at ht
  exact le_trans (mul_le_mul_of_nonneg_right ((Real.rpow_one _).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
      (by linarith only [h.hη] : (1:ℝ) ≤ 1+3*h.η))) (hb.amplitude_pos _).le) ht

theorem price (h : Bounds) :
    ∃ C > (0:ℝ), ∀ V : Annulus, 20 ≤ V.a * 2^V.L →
      ∀ τ : Length.Band, ∀ i j : ℕ, i+V.L ≤ j → (2:ℝ)^j * m τ ≤ 1 →
        ∀ᶠ N in atTop, ∀ z : Site,
          ENNReal.ofReal (unit (XY.freeState τ) j) *
            (∑ e ∈ ends V.a V.A j z, Delay.hit τ N i z e) ≤
            ENNReal.ofReal (C * (((2:ℝ)^V.L)^6 / (2:ℝ)^(j-i))) := by
  obtain ⟨U,hU,ho⟩ := charge_bound h
  let D := h.C * (pointDecayConstant * h.C / h.c)
  have hD : 0 < D := by
    have := h.hC
    have := h.hc
    have := pointDecayConstant_pos
    unfold D
    positivity
  have hK := h.hK
  refine ⟨h.K * 21^3 * U * D,by positivity,fun V hm b i j hi hw => ?_⟩
  have hp := (Length.Return.Active.band b).amplitude_pos (2^i)
  have hf := fall h b (show i ≤ j by omega) hw
  filter_upwards [retain b (V := V) hK.le h.hit hm hi hw] with N hr z
  have hh := Delay.tested b (V := V) (B := 11) (i := i) (j := j) hm hK.le
    (by positivity) hi (ho V hm b j (show V.L ≤ j by omega) hw N) (by simpa using hr) z
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(j-i))
  rw [mul_left_comm _ (h.K * 21^3 * (U * ((2:ℝ)^V.L)^6))]
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_
  unfold D
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Guard
end
