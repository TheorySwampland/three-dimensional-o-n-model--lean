module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Outer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Discard the last unpaired insertion by homogeneity in the input
layers. Its signed row requires no extra power of the small scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip

open Finset Reference NonGaussian MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Cost)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Actual.Update.Ring (Physical Step input)
open Actual.Update.Dual (reading)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s m k a d n : ℕ} {K : Channel (width m) A} {q z : Letters A}
    {H : Layers A} {G : Reverse.Row A s}
    {ν : ProbabilityMeasure Ω} {δ η B : ℝ}

theorem reading_scale (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (d : ℕ) (H : Layers A) (G : Reverse.Row A s) (t : ℝ) :
    reading hc hq d (t • H) G = t^d • reading hc hq d H G :=
  ((Power.response_form hc hq s d).map (Power.compose A s G)).scale t H

theorem scale_cost (h : Cost z k a B G) (t : ℝ) :
    Cost z k a (|t| * B) (t • G) := by
  refine ⟨by rw [LinearMap.smul_apply,h.zero,smul_zero],fun n hn f => ?_⟩
  rw [LinearMap.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (h.bound n hn f) (abs_nonneg t)).trans_eq (by ring)

theorem last (h : Physical ν η) (m n k a : ℕ) (hk : 0 < k) (hd : 0 < δ) (hB : 0 < B) :
    ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      {s : ℕ} {G : Reverse.Row A s} {H : Layers A} {y : ℝ},
      0 < y → Step ν hc q z η → Decays q (order (n+1) k) δ y H → Cost z k a B G →
      Cost q (order (n+1) k) (a+3*(n+1)) (C*y^(n+1)) (reading hc hq (n+1) H G) := by
  obtain ⟨_,_,C,hC,_,hr⟩ := Dual.result h m (n+1) k a hk hd zero_lt_one
  refine ⟨B*C,by positivity,?_⟩
  intro A _ _ _ _ q z K hc hq hz s G H y hy hs hf hg
  have hu : input (n+1) k ≤ order (n+1) k :=
    (le_sup (f := fun i => input i k) (mem_range.mpr (Nat.lt_succ_self _))).trans
      (le_max_right _ _)
  have hv : Decays q (input (n+1) k) δ 1 (y⁻¹ • H) := by
    simpa only [abs_of_pos (inv_pos.mpr hy),inv_mul_cancel₀ hy.ne'] using
      (hf.mono hu le_rfl le_rfl).scale y⁻¹
  have hp : Cost q (input (n+1) k) (a+3*(n+1)) (B*C)
      (reading hc hq (n+1) (y⁻¹ • H) G) :=
    ⟨Dual.reading_one,(hr hc hq hz hs hv (Dual.priced hg) hB.le).1⟩
  have hb := scale_cost (hp.mono (by positivity) hu le_rfl le_rfl) (y^(n+1))
  rw [← reading_scale,smul_inv_smul₀ hy.ne',abs_of_pos (pow_pos hy _),mul_comm (y^(n+1))] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip
end
