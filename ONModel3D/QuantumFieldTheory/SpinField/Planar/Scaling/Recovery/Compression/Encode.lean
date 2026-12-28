module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Compression.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Compression.Slice

/-! Read the retained coordinates as actual weighted spin sums in the
original cube. No spin outside the support of the panel is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Compression

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Report Scaling.Equator.Window
open White (Index signal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Recovery.Panel (radius)
local notation "Ω" => SpinConfiguration 2

variable {a : Spacing} {Y : Ramp.Panel} {m : ℕ} {H T B : ℝ}
    {ν : ProbabilityMeasure Ω}

def coeff (ν : ProbabilityMeasure Ω) (T : ℝ) (h : (Y.support : Set Site) ⊆ location a ⁻¹' cube)
    (G : Grid (radius a) m (Set.range (embed h)) H) (j : Fin m) (x : Site) : ℝ :=
  if hx : x ∈ Y.support then
    G.blocks.matrix (embed h (⟨x,hx⟩,G.color j)) j * White.amplitude ν T (radius a)
  else 0

theorem encode (ν : ProbabilityMeasure Ω) (T : ℝ)
    (h : (Y.support : Set Site) ⊆ location a ⁻¹' cube)
    (G : Grid (radius a) m (Set.range (embed h)) H) (σ : Ω) (j : Fin m) :
    Signal.field Y.support (coeff ν T h G j) (G.color j) σ =
      G.slice (signal ν T (radius a) (moveSpin (origin a) σ)) j := by
  rw [Signal.field,← Finset.sum_attach]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [read_embed]
  simp only [coeff,dite_eq_left i.property,mul_assoc]

theorem sample (hν : IsFreeBoundaryState betaChi ν) (hT : 0 < T) (hH : 0 < H)
    (t : Spacing) (hb : 1 / Fold.scale ν (3 * radius a) ≤ B * a.val ^ 3 * t.val)
    (h : (Y.support : Set Site) ⊆ location a ⁻¹' cube)
    (G : Grid (radius a) m (Set.range (embed h)) H) :
    ∃ W : Prediction.Sample a t (T * Real.sqrt (27*H) * B) m, ∀ σ,
      W.signal σ = G.slice (signal ν T (radius a) (moveSpin (origin a) σ)) := by
  have hw (j : Fin m) (x : Site) (hx : x ∈ Y.support) :
      |coeff ν T h G j x| ≤ T * Real.sqrt (27*H) * B * a.val ^ 3 * t.val := by
    rw [coeff,dite_eq_left hx]
    refine (White.scale_bound hν (radius_pos a) hT hH (G.bound _ _)).trans ?_
    rw [show T * Real.sqrt (27*H) / Fold.scale ν (3 * radius a) =
      T * Real.sqrt (27*H) * (1 / Fold.scale ν (3 * radius a)) by ring]
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ T * Real.sqrt (27*H))).trans_eq
      (by ring)
  exact ⟨⟨Y.support,h,coeff ν T h G,G.color,hw⟩,fun σ => funext (encode ν T h G σ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Compression
end
