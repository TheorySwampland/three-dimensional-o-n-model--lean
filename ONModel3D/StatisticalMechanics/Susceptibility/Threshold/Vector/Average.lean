module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Front
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Bump
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Smearing a separated leading magnetic point and shrinking the
support of this single test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector

open QuantumFieldTheory.SpinField Critical Planar.Stress
open Geometry Multiple.Expansion.Window
open Insertion.Radial (Space)
open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n : ℕ} {f : Fin n → RealTest}
    {z : Point 2} {r ε : ℝ}

def smear (l : Fin n → Fin 2) (hf : Valid f) (hs : Small f)
    (hz : radius z = 1/2) (hr : r < 1/16) (b : Kelvin.Bump z r) : Word :=
  ⟨n+1, Fin.cons 0 l, Fin.cons b.g f, valid_front hf hs b.compact (fun _ hx =>
    ⟨lt_trans (by norm_num) (b.range hz hr hx).1,
      lt_trans (b.range hz hr hx).2 (by norm_num)⟩)⟩

theorem average (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hf : Valid f) (hs : Small f) (hz : radius z = 1/2) (hε : 0 < ε) :
    ∃ δ > 0, ∀ r, r < δ → ∀ (hr : r < 1/16) (b : Kelvin.Bump z r),
      dist ((smear l hf hs hz hr b).vector G Δ) (front G Δ l f z) < ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (continuous_front hc l hf hs hz)
    (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun r hrδ hr b => ?_⟩
  have hv : Valid (Fin.cons b.g f) := (smear l hf hs hz hr b).valid
  obtain ⟨hi,he⟩ := integrate_front hc l hv
  let v := front G Δ l f z
  have hw := b.g.continuous.integrable_of_hasCompactSupport b.compact (μ := volume)
  have hm : (∫ y, b.g y • v) = v := by rw [integral_smul_const,b.integral,one_smul]
  change dist (window G Δ (Fin.cons 0 l) (Fin.cons b.g f)) v < ε
  rw [dist_eq_norm,he,← hm,← integral_sub hi (hw.smul_const v)]
  have hbound (y : Point 2) : ‖b.g y • front G Δ l f y - b.g y • v‖ ≤ b.g y * (ε/2) := by
    by_cases hy : b.g y = 0
    · simp [hy]
    have he : dist (front G Δ l f y) v < ε/2 :=
      hd ((b.support y (subset_tsupport _ hy)).trans hrδ)
    rw [dist_eq_norm] at he
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (b.nonneg y)]
    exact mul_le_mul_of_nonneg_left he.le (b.nonneg y)
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hw.mul_const (ε/2))
    (.of_forall hbound)) ?_
  rw [integral_mul_const,b.integral,one_mul]
  exact half_lt_self hε

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector
end
