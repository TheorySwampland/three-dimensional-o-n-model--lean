module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Ward.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Window
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Response of an arbitrary positive probe to a perturbation
bounded by a multiple of the background. Only a real interpolation
parameter is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Local

open Critical Critical.Interaction NonGaussian Filter MeasureTheory Real Set
open Collision (Window State)
open Ward (atField Positive)
open Sphere.Probe (mean transverse smul_window cluster_response cluster_ward transverse_smul)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ A B T t a b : ℝ}
    {X Y V : Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

theorem scaled_limit {f : ℕ → RealTest}
    (h : Tendsto (fun n => reading hu (f n)) atTop (𝓝 X)) (a : ℝ) :
    Tendsto (fun n => reading hu (a • f n)) atTop (𝓝 (a • X)) :=
  (h.const_smul a).congr fun _ => (map_smul (Stack.readLinear hu) _ _).symm

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))

include hν hS hp hQ in
theorem compact_increment {f g : RealTest} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : Window f) (hg : Window g) :
    let M := Rigid.normalizedLaw Q
    (a+b)*(mean M ((a+b) • f) g - mean M (a • f) g) ≤ b*mean M ((a+b) • f) g := by
  intro M
  have h := (cluster_response hν hS hp hQ (smul_window ha hf) (smul_window hb hf) hg).2.1
  rw [← add_smul,transverse_smul] at h
  have h₁ := cluster_ward hν hS hp hQ (smul_window (add_nonneg ha hb) hf) hg
  rw [transverse_smul] at h₁
  exact (mul_le_mul_of_nonneg_left h (add_nonneg ha hb)).trans_eq (by rw [h₁,mul_left_comm])

theorem increment (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : Positive u₀ X) (hy : Positive u₀ Y) :
    (a+b)*(atField ((a+b) • X) Y - atField (a • X) Y) ≤ b*atField ((a+b) • X) Y := by
  obtain ⟨f,hf,h₁⟩ := hx.limit
  obtain ⟨g,hg,h₂⟩ := hy.limit
  have hr := (Sphere.calibrate hν hS hp hQ hd).2.2
  have ht (s : ℝ) (hs : 0 ≤ s) :=
    Ward.mean_limit hr u₀ (fun n => smul_window hs (hf n)) (scaled_limit h₁ s) h₂
  have h := ht (a+b) (add_nonneg ha hb)
  exact le_of_tendsto_of_tendsto' ((h.sub (ht a ha)).const_mul _) (h.const_mul _)
    (fun n => compact_increment hν hS hp hQ ha hb (hf n) (hg n))

theorem increasing (ha : 0 ≤ a) (hab : a ≤ b) (hx : Positive u₀ X) (hy : Positive u₀ Y) :
    atField (a • X) Y ≤ atField (b • X) Y := by
  refine Ward.monotone hν hS hp hQ hd (hx.smul ha) ?_ hy
  rw [← sub_smul]
  exact hx.smul (sub_nonneg.mpr hab)

theorem bracket (hT : 0 < T) (hb : 0 ≤ b) (hfit : b ≤ T)
    (hx : Positive u₀ X) (hy : Positive u₀ Y)
    (hl : Positive u₀ (V - (T-b) • X))
    (hh : Positive u₀ ((T+b) • X - V)) :
    |atField V Y - atField (T • X) Y| ≤ b/T * atField ((2*T) • X) Y := by
  have hm := sub_nonneg.mpr hfit
  have hv : Positive u₀ V := by
    simpa only [add_sub_cancel] using (hx.smul hm).add hl
  have h₁ := Ward.monotone hν hS hp hQ hd (hx.smul hm) hl hy
  have h₂ := Ward.monotone hν hS hp hQ hd hv hh hy
  have h₃ := increment hν hS hp hQ hd hm hb hx hy
  rw [sub_add_cancel] at h₃
  have h₄ := increment hν hS hp hQ hd hT.le hb hx hy
  have h₅ := increasing hν hS hp hQ hd hT.le (le_add_of_nonneg_right hb) hx hy
  have h₆ := increasing hν hS hp hQ hd (add_nonneg hT.le hb)
    (show T+b ≤ 2*T by linarith only [hfit]) hx hy
  rw [div_mul_eq_mul_div,le_div_iff₀ hT]
  rw [show |atField V Y - atField (T • X) Y| * T = |(atField V Y - atField (T • X) Y) * T| by
    rw [abs_mul,abs_of_pos hT],abs_le]
  constructor
  · linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hT.le,
      mul_le_mul_of_nonneg_left (h₅.trans h₆) hb]
  linarith only [h₄,mul_le_mul_of_nonneg_left h₂ hT.le,
    mul_le_mul_of_nonneg_left h₅ hb,mul_le_mul_of_nonneg_left h₆ hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Local
