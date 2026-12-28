module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! A common set of three sampling boxes at an outer record.
The gain uses only the ordinary record, independently of the
exponent controlling the second harmonic. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic

open Filter NonGaussian Bridge NearLeg Ratio
open Ratio.Mark (width_same one_leg background)
open StatisticalMechanics.PhaseDiagram
open Collision (State)
open Collision.Fusion (A B)
open Collision.Fusion.Estimate (far H Apart excess)
open Critical (slidingConstant slidingConstant_pos)
open Return (Active)

variable {ν : State} {p ρ C K Z : ℝ} {j d : ℕ} {x v y : Site}

theorem width_same {ρ : ℝ} (hr : Charge.Regular (B ν) (-ρ) C (2^j)) :
    width ν ρ j ≤ C * B ν (2^j) :=
  (Long.Range.dyadicWeight_le_weight ..).trans ((Long.Range.regular_iff_weight
    (by positivity)).mp hr)

private theorem error (hν : Active ν) (hZ : 1 ≤ Z) (h : ∀ i, Control ν ρ i Z)
    (hr : Charge.Regular (B ν) (-ρ) C (2^j)) (hd : d ≤ j)
    (hy : (↑(2^j:ℕ):ℝ) ≤ dist x y) (hv : (2:ℝ)^(j-d) ≤ dist v y)
    (hg : A ν (2^j) ≤ K * twoPoint ν (x-y)) :
    H ν y x v ≤ twoPoint ν (x-y) *
      ((Z * slidingConstant * K * (((2:ℝ)^d)^ρ * C)) * B ν (2^j)) := by
  have hz := zero_lt_one.trans_le hZ
  have hs := slidingConstant_pos
  have hx := hν.twoPoint_nonneg (x-y)
  have hw : width ν ρ (j-d) ≤ (((2:ℝ)^d)^ρ * C) * B ν (2^j) := by
    have he : (2:ℝ)^j / 2^(j-d) = 2^d := by
      rw [div_eq_iff (by positivity),← pow_add,Nat.add_sub_of_le hd]
    have h₁ := Long.Range.dyadicWeight_scale (B ν) ρ (Nat.sub_le j d)
    rw [he] at h₁
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left (width_same hr) (by positivity))
  rw [H,fourPoint_comm_right]
  refine (one_leg hν hZ h (Nat.sub_le j d) (x := y) (u := v) (v := x)
    (by rw [dist_comm,Nat.cast_pow,Nat.cast_two]; exact hv)
    (by rw [dist_comm]; exact hy)).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) hw
    (hν.width_pos _ _).le (mul_nonneg (by positivity) ((hν.A_pos (by positivity)).le.trans hg))).trans_eq
      (by ring)

theorem patch (hp : 0 < p) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hC : 1 ≤ C) :
    ∃ δ a K : ℝ, 0 < δ ∧ 0 < a ∧ 0 < K ∧ ∀ᶠ j : ℕ in atTop,
      ∀ β : Band,
        let ν := XY.freeState (β:ℝ)
        let x := anchor (2^j)
        Charge.Regular (boxSum ν) p C (2^j) →
        Charge.Regular (B ν) (-ρ) C (2^j) →
        ∃ U V Y : Finset Site, δ * ((↑(2^j:ℕ):ℝ)^3) ≤ U.card ∧
          δ * ((↑(2^j:ℕ):ℝ)^3) ≤ V.card ∧ δ * ((↑(2^j:ℕ):ℝ)^3) ≤ Y.card ∧
          ∀ u ∈ U, ∀ v ∈ V, Apart (2^j) δ u v Y ∧
          ∀ y ∈ Y, a * (A ν (2^j) * B ν (2^j)^2) ≤
            excess ν x u v y + K * B ν (2^j) * H ν x y u := by
  obtain ⟨K,hK,hmag⟩ := Geometry.lower_pos hp hC 9
  have hf := factor_pos
  obtain ⟨d,hd',hgain⟩ := Geometry.gain_pos hp hC (show 0 < factor*K*(3*factor+1) by positivity)
  obtain ⟨δ,hδ,hbox⟩ := Collision.Fusion.Estimate.Patch.boxes d (by omega)
  obtain ⟨b,hb,hcharge⟩ := Return.Patch.amplitude_multiple ρ hC 27
  obtain ⟨Z,hZ,hz⟩ := Window.uniform hρ hρ'
  have hS := slidingConstant_pos
  have hZ' := zero_lt_one.trans_le hZ
  have hC' := zero_lt_one.trans_le hC
  let F := Z * slidingConstant * K * (((2:ℝ)^d)^ρ * C)
  have hF : 0 < F := by unfold F; positivity
  refine ⟨δ,b^2/4,F/4,hδ,by positivity,by positivity,?_⟩
  filter_upwards [hmag,eventually_ge_atTop d] with j ht hj β
  intro ν x hw hr
  have hν := Active.band β
  have hR : 0 < (2:ℕ)^j := by positivity
  have h₀ := hν.A_pos hR
  have h₁ : 0 < B ν (2^j) := hν.amplitude_pos _
  obtain ⟨U,V,Y,hU,hV,hY,he⟩ := hbox j hj
  refine ⟨U,V,Y,by simpa only [Nat.cast_pow,Nat.cast_two] using hU,
    by simpa only [Nat.cast_pow,Nat.cast_two] using hV,
    by simpa only [Nat.cast_pow,Nat.cast_two] using hY,fun u hu v hv => ?_⟩
  obtain ⟨ha,hdis,hs⟩ := he u hu v hv
  refine ⟨ha,fun y hy => ?_⟩
  have hy' := outside (Critical.Cut.box_subset (show 2^j ≤ 5*2^j/2 by omega) (ha.near hy))
  have hm := ht hν hw _ hy'.2
  have hbg := background hν hR hK hy'.1 (ht hν hw _ (outside ha.left).2) hdis
    (hgain hν j hj hw _ (hs y hy).1)
  have h₂ : b^2 * B ν (2^j)^2 ≤ Charge.kernel ν (x-y) := by
    have hh := hcharge hν j (by omega) hr
    rw [← mul_pow]
    refine (pow_le_pow_left₀ (mul_pos hb h₁).le hh 2).trans ?_
    rw [Qualification.amplitude,Real.sq_sqrt (show 0 ≤ Charge.axial ν _ from
      (hν.kernel_pos _).le)]
    exact hν.kernel_order.axis_le ((Charge.Cube.l1_le hy'.2).trans_eq (by ring))
  have h₃ := error hν hZ (hz β) hr hj hy'.1 (hs y hy).2 hm
  have h₄ := Return.Patch.exchange hν h₀.le h₂ hbg h₃
  refine le_trans (le_of_eq (by ring : _ = A ν (2^j) * (b^2 * B ν (2^j)^2) / 4)) (h₄.trans_eq ?_)
  unfold F
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic
