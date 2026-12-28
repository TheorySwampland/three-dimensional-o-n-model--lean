module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Exchange

/-! A reverse marked exchange on many points, paid entirely by
the axial value and charge amplitude at the record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare

open StatisticalMechanics.PhaseDiagram NonGaussian NonGaussian.NearLeg
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Bridge
open Scaling.Collision (State)

open Scaling.Collision.Fusion (B)
open Scaling.Collision.Fusion.Estimate (far H Apart excess)
open Ratio.Mark (width_same)

variable {ν : State} {C K Z J ρ : ℝ} {j d R : ℕ} {x u v y : Site}

private theorem background (hν : Active ν) (hK : 0 < K)
    (hy : (R:ℝ) ≤ dist x y) (hu : axial ν R ≤ K * twoPoint ν (x-u))
    (huv : (R:ℝ) ≤ dist v u) (hg : 4*K * axial ν R ≤ twoPoint ν (v-y)) :
    twoPoint ν (x-y) * (2 * twoPoint ν (v-u) + axial ν R) ≤ fourPoint ν x v y u := by
  have hc : twoPoint ν (x-y) ≤ K * twoPoint ν (x-u) :=
    (hν.magnetic_order.le_axis (v:=R) (by rwa [← dist_eq_norm])).trans hu
  have hv : twoPoint ν (v-u) ≤ axial ν R := hν.magnetic_order.le_axis (by rwa [← dist_eq_norm])
  have ha := hν.axial_pos R
  have hx := hν.twoPoint_nonneg (x-u)
  have h : twoPoint ν (x-y) * (3 * twoPoint ν (v-u) + axial ν R) ≤
      twoPoint ν (x-u) * twoPoint ν (v-y) := by
    have := hν.twoPoint_nonneg (v-u)
    calc
      _ ≤ K * twoPoint ν (x-u) * (4 * axial ν R) :=
        mul_le_mul hc (by linarith only [hv]) (by positivity) (by positivity)
      _ = twoPoint ν (x-u) * (4*K * axial ν R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hx
  exact le_trans (by linarith only [h]) (Return.Patch.determinant hν x u v y)

theorem margin (hj : 4 ≤ j) (hd : d+7 ≤ j) :
    8 * ((2^(j-4):ℕ):ℝ) + 64*(2:ℝ)^d ≤ (↑(2^j:ℕ):ℝ) := by
  have h₁ : 16*(2:ℝ)^(j-4) = 2^j := by
    rw [show (16:ℝ) = 2^4 by norm_num, ← pow_add,Nat.add_sub_of_le hj]
  have h₂ : 128*(2:ℝ)^d ≤ 2^j := by
    rw [show (128:ℝ) = 2^7 by norm_num,mul_comm,← pow_add]
    exact pow_le_pow_right₀ one_le_two hd
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two]
  linarith only [h₁,h₂]

private theorem error (hν : Active ν) (hZ : 1 ≤ Z) (h : ∀ R i, Axis.Estimate ν ρ R i Z)
    (hJ : 0 < J) (hs : axial ν (2^(j-4)) ≤ J * axial ν (2^j)) (hm : 8 ≤ d)
    (hr : Charge.Regular (B ν) (-ρ) C (2^j)) (hd : d ≤ j)
    (hy : (↑(2^j:ℕ):ℝ) ≤ dist x y) (hv : (2:ℝ)^(j-d) ≤ dist v y)
    (hg : axial ν (2^j) ≤ K * twoPoint ν (x-y)) :
    H ν y x v ≤ twoPoint ν (x-y) *
      ((Z * J * K * (((2:ℝ)^d)^ρ * C)) * B ν (2^j)) := by
  have hz := zero_lt_one.trans_le hZ
  have hw : width ν ρ (j-d) ≤ (((2:ℝ)^d)^ρ * C) * B ν (2^j) := by
    have he : (2:ℝ)^j / 2^(j-d) = 2^d := by
      rw [div_eq_iff (by positivity),← pow_add,Nat.add_sub_of_le hd]
    have h₁ := Long.Range.dyadicWeight_scale (B ν) ρ (Nat.sub_le j d)
    rw [he] at h₁
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left (width_same hr) (by positivity))
  rw [H,fourPoint_comm_right]
  rw [Return.Label.center hν]
  refine (h _ (j-d) _ _ (by rw [← dist_eq_norm]; exact hv)
    (by rw [← dist_eq_norm]; exact (margin (j:=j) (by omega) (by omega : j-d+7 ≤ j)).trans hy)).trans ?_
  have ha := hs.trans (mul_le_mul_of_nonneg_left hg hJ.le)
  have hb := (hν.axial_nonneg _).trans ha
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ha hz.le) hw
    (hν.width_pos _ _).le (mul_nonneg hz.le hb)).trans_eq (by ring)

theorem patch_all (hρ : 0 ≤ ρ) (hh : ρ < 3) (hC : 1 ≤ C) :
    ∃ δ a K : ℝ, 0 < δ ∧ 0 < a ∧ 0 < K ∧ ∃ d : ℕ,
      ∀ (β : Band) (j : ℕ), d ≤ j →
        let ν := XY.freeState (β:ℝ)
        let x := far (2^j)
        Charge.Regular (B ν) (-ρ) C (2^j) →
        ∃ U V Y : Finset Site, δ * ((↑(2^j:ℕ):ℝ)^3) ≤ U.card ∧
          δ * ((↑(2^j:ℕ):ℝ)^3) ≤ V.card ∧ δ * ((↑(2^j:ℕ):ℝ)^3) ≤ Y.card ∧
          ∀ u ∈ U, ∀ v ∈ V, Apart (2^j) δ u v Y ∧
          ∀ y ∈ Y, a * (axial ν (2^j) * B ν (2^j)^2) ≤
            excess ν x u v y + K * B ν (2^j) * H ν x y u := by
  obtain ⟨K,hK,hmag⟩ := outside hρ hh hC 8
  obtain ⟨J,hJ,hshift⟩ := shift hρ hh hC 4
  obtain ⟨d,hd',hgain⟩ := gain (show 0 < 4*K by positivity)
  obtain ⟨δ,hδ,hbox⟩ := Scaling.Collision.Fusion.Estimate.Patch.boxes d (by omega)
  obtain ⟨b,hb,hcharge⟩ := Return.Patch.amplitude_multiple ρ hC 24
  obtain ⟨Z,hZ,hz⟩ := Axis.uniform hρ hh
  have hZ' := zero_lt_one.trans_le hZ
  have hC' := zero_lt_one.trans_le hC
  let F := Z * J * K * (((2:ℝ)^d)^ρ * C)
  have hF : 0 < F := by unfold F; positivity
  refine ⟨δ,b^2/4,F/4,hδ,by positivity,by positivity,max d 10,?_⟩
  intro β j hj' ν x hr
  have hj : d ≤ j := by omega
  have hν := Active.band β
  have h₀ := hν.axial_pos (2^j)
  have h₁ : 0 < B ν (2^j) := hν.amplitude_pos _
  obtain ⟨U,V,Y,hU,hV,hY,he⟩ := hbox j hj
  refine ⟨U,V,Y,by simpa only [Nat.cast_pow,Nat.cast_two] using hU,
    by simpa only [Nat.cast_pow,Nat.cast_two] using hV,
    by simpa only [Nat.cast_pow,Nat.cast_two] using hY,fun u hu v hv => ?_⟩
  obtain ⟨ha,hdis,hs⟩ := he u hu v hv
  refine ⟨ha,fun y hy => ?_⟩
  have hy' := Ratio.Mark.outside (Critical.Cut.box_subset (show 2^j ≤ 5*2^j/2 by omega) (ha.near hy))
  have hm := hmag β j (by omega) hr _ hy'.2
  have hbg := background hν hK hy'.1 (hmag β j (by omega) hr _ (Ratio.Mark.outside ha.left).2) hdis
    (hgain hν j hj _ (hs y hy).1)
  have h₂ : b^2 * B ν (2^j)^2 ≤ Charge.kernel ν (x-y) := by
    have hh := hcharge hν j (by omega) hr
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (mul_pos hb h₁).le hh 2).trans ?_
    rw [Qualification.amplitude,Real.sq_sqrt (show 0 ≤ Charge.axial ν _ from
      (hν.kernel_pos _).le)]
    exact hν.kernel_order.axis_le ((Charge.Cube.l1_le hy'.2).trans_eq (by ring))
  have h₃ := error hν hZ (hz β) hJ (hshift β j (by omega) hr) hd' hr hj hy'.1 (hs y hy).2 hm
  have h₄ := Return.Patch.exchange hν h₀.le h₂ hbg h₃
  refine le_trans (le_of_eq (by ring : _ = axial ν (2^j) * (b^2 * B ν (2^j)^2) / 4)) (h₄.trans_eq ?_)
  unfold F
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare
