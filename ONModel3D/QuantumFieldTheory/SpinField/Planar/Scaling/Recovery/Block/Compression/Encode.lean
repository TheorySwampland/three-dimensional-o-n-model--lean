module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Compression.Slice
import Mathlib.Tactic.Ring

/-! Every retained coordinate is a magnetic test with the original
panel support and a coefficient bound uniform in the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report
open White.Predict (Coord vector)
open Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2
open White (Index signal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Recovery.Compression (Grid)

variable {K m : ℕ} {a t : Spacing} {U : Set (Point 2)} {Y : Ramp.Panel}
    {ν : ProbabilityMeasure Ω} {H M B T d : ℝ}
open Stress.Fixed.Construction

def coeff (ν : ProbabilityMeasure Ω) (T : ℝ)
    (hK : 0 < K) (h : Y.support ⊆ box (width K a))
    (G : Grid (radius K a) m (Set.range (embed hK h)) H) (j : Fin m) (x : Site) : ℝ :=
  if hx : x ∈ Y.support then
    G.blocks.matrix (embed hK h (⟨x,hx⟩,G.color j)) j * White.amplitude ν T (radius K a)
  else 0

theorem encode (ν : ProbabilityMeasure Ω) (T : ℝ)
    (hK : 0 < K) (h : Y.support ⊆ box (width K a))
    (G : Grid (radius K a) m (Set.range (embed hK h)) H) (σ : Ω) (j : Fin m) :
    Signal.field Y.support (coeff ν T hK h G j) (G.color j) σ =
      G.slice (signal ν T (radius K a) (moveSpin (origin K a) σ)) j := by
  rw [Signal.field, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [read_embed]
  simp only [coeff, dite_eq_left i.property, mul_assoc]

/-- There is no contribution from the extra sites of the annulus. -/
theorem sample (hν : IsFreeBoundaryState betaChi ν) (hT : 0 < T) (hH : 0 < H)
    (hK : 0 < K) (h : Y.support ⊆ box (width K a))
    (hu : (Y.support : Set Site) ⊆ location a ⁻¹' U) (t : Spacing)
    (hb : Critical.amplitude ν (meshRadius a) ≤ B * a.val ^ 3 * t.val)
    (G : Grid (radius K a) m (Set.range (embed hK h)) H) :
    ∃ W : Prediction.Sample U a t (T * Real.sqrt (27*H) * B) m, W.sites = Y.support ∧
      ∀ σ, W.signal σ = G.slice (signal ν T (radius K a) (moveSpin (origin K a) σ)) := by
  have hw (j : Fin m) (x : Site) (hx : x ∈ Y.support) :
      |coeff ν T hK h G j x| ≤ T * Real.sqrt (27*H) * B * a.val ^ 3 * t.val := by
    rw [coeff, dite_eq_left hx]
    refine (White.scale_bound hν (radius_pos hK a) hT hH (G.bound _ _)).trans ?_
    rw [show T * Real.sqrt (27*H) / Fold.scale ν (3 * radius K a) =
      T * Real.sqrt (27*H) * (1 / Fold.scale ν (3 * radius K a)) by ring]
    exact (mul_le_mul_of_nonneg_left ((scale hν hK a).trans hb)
      (by positivity : 0 ≤ T * Real.sqrt (27*H))).trans_eq (by ring)
  exact ⟨⟨Y.support,hu,coeff ν T hK h G,G.color,hw⟩, rfl, fun σ => funext (encode ν T hK h G σ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression
end
