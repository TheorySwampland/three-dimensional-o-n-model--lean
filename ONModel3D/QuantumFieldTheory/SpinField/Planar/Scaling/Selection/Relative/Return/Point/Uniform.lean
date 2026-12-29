module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Point.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Quadratic hit estimate at the susceptibility threshold. The scale
cutoff is independent of the finite volume and of the weak endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Point

open Filter MeasureTheory NonGaussian NonGaussian.Bridge
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Current.Twist.Row Current.Twist.Row.Aperture.Time
open StatisticalMechanics.PhaseDiagram
open Thermal.Length Thermal.Length.Arrival

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem harmonic (hν : IsFreeBoundaryState betaChi ν) :
    ∃ F ≥ (1:ℝ), ∀ t, Charge.Regular (amplitude ν) (-(3/2)) F t := by
  obtain ⟨δ,A,hδ,hA,ha⟩ := (Current.Twist.contact_bounds hν).charge
  obtain ⟨C,hC,hc⟩ := Record.Axis.harmonic_history hν hδ hA
  refine ⟨max 1 C,le_max_left ..,fun t r hr hrt => ?_⟩
  have hx : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (t:ℝ) := Nat.cast_pos.mpr (hr.trans hrt)
  have hu := Real.rpow_le_rpow_of_exponent_ge (div_pos hx hy)
    ((div_le_one hy).mpr (Nat.cast_le.mpr hrt))
    (show -(3/2:ℝ) ≤ -((3-δ)/2) by linarith only [hδ])
  exact (hc t (ha t) r hr hrt).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_right ..) hu (by positivity) (hC.le.trans (le_max_right ..)))
    (amplitude_pos hν _).le)

theorem uniform :
    ∃ L : ℕ, 12 ≤ L ∧ ∃ C > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ q z, Linear.Clear (N := N) q z (L * 2^(j+3)) → ∀ a b : ↥(box N),
      (↑(100*2^j:ℕ):ℝ) ≤ ‖a.val-b.val‖ → ∀ u ∈ box (3*2^(j+3)),
        hit N q z (2^j) a b ^ 2 * amplitude (XY.freeState betaChi) (2^(j+3)) ≤
          C * response (graph N) q a b * four (graph N) a b (place N z u) (place N z u) q := by
  obtain ⟨F,hF,hf⟩ := harmonic free_at_chi
  obtain ⟨e,he,k,hk,L,hL,hw⟩ := Label.Diagonal.uniform
    (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num) hF
  obtain ⟨l,hl,_,_,_,_,hp⟩ := Remote.peaks Current.bounded_twist
  obtain ⟨K,hK,hr⟩ := (hp.sources 0).roots hl
  obtain ⟨B,hB,hb⟩ := Equator.Window.Bridge.Mesh.regular free_at_chi Current.bounded_twist
  obtain ⟨c,hc,hd⟩ := Record.Axis.density_lower free_at_chi (by norm_num : (1:ℝ) ≤ 3/2)
    hB hb 1
  let d := l+8
  have hd' : l+8 ≤ 2^d := d.lt_two_pow_self.le
  let U := max (Linear.price K (8*2^d))
    (e/c * Linear.price K (2^d) ^ 2 * ((8:ℝ)^3)^2)
  refine ⟨L,hL,1 + U^2 * fee k,add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sq_nonneg _) (fee_pos hk).le),?_⟩
  filter_upwards [eventually_ge_atTop d] with j hj
  have hβ : betaChi ∈ Set.Icc (betaChi / 2) betaChi := ⟨half_le_self betaChi_pos.le,le_rfl⟩
  filter_upwards [hr betaChi hβ (j-d) (by rw [Thermal.m_betaChi,mul_zero])] with N hN
  intro q z hq a b hab u hu
  have ht : 1 ≤ (2:ℕ)^(j+3) := one_le_pow₀ one_le_two
  have hlocal := (hw k le_rfl L le_rfl).1 Label.critical _ ht (hf (2^(j+3))) N z 0 q
    (by simpa only [add_zero] using hq) (box (3*2^(j+3)))
    (fun x hx => Jump.mem_tile.mpr (by rwa [sub_zero])) (Jump.tile_size ht).1
  have hden := hd _ ht
  rw [one_mul] at hden
  have hs := previous he hc (j := j+3) hden (show j-d ≤ j+3 by omega)
  have ho := together hK.le hl hN hd' (by rw [← pow_add,Nat.add_sub_of_le hj])
    (by rw [pow_add,mul_comm];norm_num : (2:ℕ)^(j+3) = 8*2^j)
    (by omega) hq hlocal (div_pos he hc).le hs hab
  exact (squared hlocal a b hu ho).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (response_nonneg ..))
    (four_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Point
