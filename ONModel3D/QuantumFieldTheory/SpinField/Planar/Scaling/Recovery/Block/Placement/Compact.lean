module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement.Test
import Mathlib.Tactic.Linarith

/-! Fixed compact rectangles and exterior strips with a positive margin
from the limiting boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement

open Critical Filter QFTInfra.Foundation StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open scoped Topology

variable {a : ℕ → Spacing} {e : ℕ → Site × Site} {u v : Point 2}

variable {d : ℝ} {b : Spacing} {p : Site × Site} {x : Site} {k : ℕ}

def central (u v : Point 2) (d : ℝ) : Set (Point 2) :=
  Set.Icc (fun j => u j + d/2) (fun j => v j - d/2)

def ring (u v : Point 2) (d B : ℝ) : Set (Point 2) :=
  Set.Icc (fun j => u j - d/2 - B) (fun j => v j + d/2 + B) ∩
    {x | ∃ j, x j ≤ u j - d/2 ∨ v j + d/2 ≤ x j}

theorem central_inside (hd : 0 < d) : central u v d ⊆ inside u v := by
  intro x hx j
  constructor <;> linarith only [hx.1 j,hx.2 j,hd]

theorem ring_compact (u v : Point 2) (d B : ℝ) : IsCompact (ring u v d B) := by
  unfold ring
  apply isCompact_Icc.inter_right
  rw [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun j =>
    (isClosed_le (continuous_apply j) continuous_const).union
      (isClosed_le continuous_const (continuous_apply j))

theorem ring_outside (hd : 0 < d) {B : ℝ} : ring u v d B ⊆ outside u v := by
  intro x hx
  obtain ⟨j,hj⟩ := hx.2
  exact ⟨j,hj.imp (fun h => by linarith only [h,hd]) (fun h => by linarith only [h,hd])⟩

def Close (b : Spacing) (p : Site × Site) (u v : Point 2) (d : ℝ) : Prop :=
  ∀ j, |location b p.1 j - u j| < d/2 ∧ |location b p.2 j - v j| < d/2

theorem close
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v)) (hd : 0 < d) :
    ∀ᶠ i in atTop, Close (a i) (e i) u v d := by
  unfold Close
  refine eventually_all.mpr fun j => ?_
  have hp := half_pos hd
  simpa only [Real.dist_eq] using
    (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hu j) (d/2) hp).and
      (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hv j) (d/2) hp)

theorem eroded (b : Spacing) :
    x ∈ rect (erode p k) ↔
    ∀ j, location b p.1 j + b.val*k ≤ location b x j ∧
      location b x j ≤ location b p.2 j - b.val*k := by
  rw [mem_physical (b := b)]
  simp only [erode,location,Int.cast_add,Int.cast_sub,Int.cast_natCast,mul_add,mul_sub]

theorem inflated (b : Spacing) :
    x ∈ rect (inflate p k) ↔
    ∀ j, location b p.1 j - b.val*k ≤ location b x j ∧
      location b x j ≤ location b p.2 j + b.val*k := by
  rw [mem_physical (b := b)]
  simp only [inflate,location,Int.cast_add,Int.cast_sub,Int.cast_natCast,mul_add,mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement
end
