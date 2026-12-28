module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Witness

/-! Bring a third endpoint to an arbitrary smaller scale, with no
limit at infinity. The same-sign triangle at the two endpoints of the
marked witness recovers a comparison with the inner charge width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio

open NonGaussian Bridge NearLeg
open StatisticalMechanics.PhaseDiagram
open Collision (State)
open Collision.Fusion (A B)
open Collision.Fusion.Estimate (H)
open Return (Active)
open Critical (slidingConstant slidingConstant_pos)

variable {ν : State} {a c C D Z : ℝ} {i j : ℕ} {u v w : Site}

private theorem product (hν : Active ν) (hZ : 1 ≤ Z) (hh : ∀ k, Control ν 2 k Z)
    (hij : i ≤ j) (hw : (↑(2^i:ℕ):ℝ) ≤ ‖w‖) (hu : (↑(2^j:ℕ):ℝ) ≤ ‖u‖)
    (hv : (↑(2^j:ℕ):ℝ) ≤ ‖v‖) :
    H ν 0 u w * twoPoint ν v ≤
      Z * slidingConstant * A ν (2^j) * width ν 2 i * (factor * A ν (2^j)) := by
  have h₀ := zero_lt_one.trans_le hZ
  have h₁ := slidingConstant_pos
  have ha := hν.A_pos (by positivity : 0 < (2:ℕ)^j)
  have hb := hν.width_pos 2 i
  rw [H,fourPoint_comm_right]
  refine mul_le_mul (Mark.one_leg hν hZ hh hij (x := 0) (u := w) (v := u)
    (by rw [dist_zero_left]; exact hw) (by rw [dist_zero_left]; exact hu)) ?_
    (hν.twoPoint_nonneg v) (by positivity)
  simpa only [sub_zero] using Mark.short_leg hν (by positivity : 0 < (2:ℕ)^j)
    (x := v) (u := 0) (by rw [dist_zero_right]; exact hv)

/-- The outer endpoint needs a charge history but the inner endpoint
only contributes its dyadic envelope. -/
theorem triangle (hν : Active ν) (hZ : 1 ≤ Z) (hh : ∀ k, Control ν 2 k Z)
    (hij : i ≤ j) (hu : (↑(2^j:ℕ):ℝ) ≤ ‖u‖) (hv : (↑(2^j:ℕ):ℝ) ≤ ‖v‖)
    (hl : a * (A ν (2^j) * B ν (2^j)) ≤ H ν 0 u v) :
    a * B ν (2^j) * Critical.Drop.axial ν (2^i) ≤
      2 * Z * slidingConstant * factor * width ν 2 i * A ν (2^j) := by
  let w : Site := Pi.single 0 ((2^i:ℕ):ℤ)
  have hw : (↑(2^i:ℕ):ℝ) ≤ ‖w‖ := by
    rw [show w = Pi.single 0 ((2^i:ℕ):ℤ) from rfl,Pi.norm_single,Int.norm_eq_abs]
    push_cast
    exact le_abs_self _
  have htr := Return.Label.origin_triangle hν u v w
  apply le_of_mul_le_mul_left _ (hν.A_pos (by positivity : 0 < (2:ℕ)^j))
  have hx := (mul_le_mul_of_nonneg_right hl (hν.twoPoint_nonneg w)).trans
    (htr.trans (add_le_add (product hν hZ hh hij hw hu hv) (product hν hZ hh hij hw hv hu)))
  change A ν (2^j) * (a * B ν (2^j) * twoPoint ν w) ≤ _
  linarith only [hx]

private theorem cancel {b B w U g G Q : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hg : 0 < g) (hG : 0 < G) (hQ : 0 < Q) (hw : 0 < w)
    (hu : c * U ≤ G) (h : w ≤ C * b) (ht : a*B*g ≤ Q*w*U) :
    B/G ≤ Q*C/(a*c) * (b/g) := by
  have hl : a*B*g ≤ Q * (C*b) * (G/c) :=
    ht.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀' hc).mpr hu) (mul_pos hQ hw).le |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hQ.le) (by positivity)))
  field_simp at hl ⊢
  linarith only [hl]

theorem at_records (hc : 0 < c) (hd : Density D c) (hC : 1 ≤ C) :
    ∃ Q > (0:ℝ), ∃ N : ℕ, ∀ (β : Band) (i j : ℕ), i ≤ j → N ≤ j → (2:ℝ)^j * m β ≤ D →
      Charge.Regular (B (XY.freeState β)) (-(2:ℝ)) C (2^i) →
      Charge.Regular (B (XY.freeState β)) (-(2:ℝ)) C (2^j) →
        relative β j ≤ Q * relative β i := by
  obtain ⟨a,ha,N,hw⟩ := Mark.witness hC hc hd
  obtain ⟨Z,hZ,hz⟩ := Window.uniform (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hf := factor_pos
  have hs := slidingConstant_pos
  have hZ' := zero_lt_one.trans_le hZ
  have hC' := zero_lt_one.trans_le hC
  refine ⟨2 * Z * slidingConstant * factor * C / (a*c),by positivity,N,?_⟩
  intro β i j hij hj hm hi hr
  have hν := Active.band β
  obtain ⟨u,v,hu,hv,h⟩ := hw β j hj hm hr
  have ht := triangle hν hZ (hz β) hij hu hv h
  have hu' := hd β β.property (2^j) (one_le_pow₀ one_le_two)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hm)
  exact cancel ha hc (hν.axial_pos _) (hν.axial_pos _) (by positivity)
    (hν.width_pos 2 i) hu' (Mark.width_same hi) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio
