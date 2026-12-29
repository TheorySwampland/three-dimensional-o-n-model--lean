module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Packed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A physical ball carrying a positive field around a fixed sensor
controls the entire exterior, independently of its strength. The
inverse cubic rate includes the transverse observable itself. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical MeasureTheory Set Real
open Collision (Window State)
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)

theorem shield :
    ∃ C : ℝ, 0 < C ∧ ∀ {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2},
      IsFreeBoundaryState betaChi ν → IsRawField S → p ≠ 0 → Q ∈ clusterLaws ν S p →
      ∀ {a b f : RealTest} {R c : ℝ}, Window a → Window b → Window f →
      512 ≤ R → 0 < c → (∀ x, radius x ≤ R → c ≤ a x) → (∀ x, radius x ≤ R → b x = 0) →
      (∀ x, f x ≤ 1) → (∀ x, 2 < ‖x‖ → f x = 0) →
      transverse (Rigid.normalizedLaw Q) (a+b) f b ∈ Icc 0 (C/(c*R^3)) := by
  obtain ⟨C,hC,h⟩ := packed_response
  refine ⟨512^3*C,by positivity,?_⟩
  intro ν S p Q hν hS hp hQ a b f R c ha hb hf hR hc hs ho hl hi
  let n := ⌊R/512⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hr : 0 < R := by linarith only [hR]
  have hu : 256 * (n:ℝ) ≤ R := by
    dsimp only [n]
    push_cast
    linarith only [hR,Nat.floor_le (show 0 ≤ R/512 by positivity)]
  have hd : R ≤ 512 * (n:ℝ) := by
    dsimp only [n]
    push_cast
    linarith only [Nat.lt_floor_add_one (R/512)]
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hm := h hν hS hp hQ ha hb hf hn hc.le
    (fun x hx => hs x (by linarith only [Collision.Ring.radius_le_two_norm x,hx,hu,hn']))
    (fun x hx => ho x (by linarith only [Collision.Ring.radius_le_two_norm x,hx,hu,hn'])) hl hi
  obtain ⟨h₁,h₂,_⟩ := cluster_response hν hS hp hQ ha hb hf
  have hn₀ := h₁.trans h₂
  let K := transverse (Rigid.normalizedLaw Q) (a+b) f b
  refine ⟨hn₀,(le_div_iff₀ (by positivity : 0 < c * R^3)).mpr ?_⟩
  calc
    K * (c * R^3) ≤ K * (c * (512*n)^3) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hd 3) hc.le) hn₀
    _ = 512^3 * ((n:ℝ)^3 * c * K) := by ring
    _ ≤ 512^3*C := mul_le_mul_of_nonneg_left hm (by norm_num)

theorem flat_window (Δ : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Window (flatTest Δ hs) :=
  ⟨flatWeight_compact Δ hs,flatWeight_nonneg Δ hs.1⟩

theorem flat_small (Δ : ℝ) (hd : Δ ≤ 3) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (x : Point 2) :
    flatTest Δ hs x ≤ 1 := by
  rw [flatTest_apply,flatWeight]
  have hp : 0 ≤ s*radius x^2/4 :=
    div_nonneg (mul_nonneg hs.1 (sq_nonneg _)) (by norm_num)
  exact (mul_le_of_le_one_right (rpow_nonneg (add_nonneg zero_le_one hp) _) (smoothTransition.le_one _)).trans
    (rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right hp) (by linarith only [hd]))

theorem flat_far (Δ : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (x : Point 2) (hx : 2 < ‖x‖) :
    flatTest Δ hs x = 0 := by
  rw [flatTest_apply]
  by_contra he
  have h := flatWeight_support Δ hs (subset_tsupport _ he)
  rw [Metric.mem_closedBall,dist_zero_right] at h
  exact hx.not_ge h

theorem base_lower {s Δ R : ℝ} (hd : Δ ∈ Ioo (0:ℝ) (3/2))
    (hs : 0 ≤ s) (hr : s*R^2 ≤ 1) {x : Point 2} (hx : radius x ≤ R) :
    (2:ℝ)^(-(3:ℝ)) ≤ base Δ s x := by
  have hb := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ radius x from sqrt_nonneg _) hx 2) hs
  exact (rpow_le_rpow_of_exponent_le one_le_two
    (show -(3:ℝ) ≤ -(3-Δ) by linarith only [hd.1])).trans
    (rpow_le_rpow_of_nonpos (by positivity : 0 < 1+s*radius x^2/4)
      (by linarith only [hr,hb]) (by linarith only [hd.2]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
