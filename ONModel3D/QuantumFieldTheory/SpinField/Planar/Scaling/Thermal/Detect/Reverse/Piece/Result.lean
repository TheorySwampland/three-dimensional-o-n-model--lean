module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece.Borel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece.Power
import Mathlib.Tactic.Ring

/-! One edge piece changes a cut mean by a power of its relative width,
with constants common to all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Stress.Fixed.Construction.Reverse.Piece
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian WallGate
open scoped Topology

open Critical.Cut (crossing)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D J K : Finset LatticeBond}
  {A B S I : Finset Site} {F G : Observable} {M δ : ℝ} {r k g m : ℕ}

theorem window_estimate (w : Window r k g m D K)
    (hν : Row β ν) (hd : Disjoint D K)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h₁ : Price (crossing (box (4 * (k - g)))) (box r ∪ w.S) M)
    (h₂ : Price K (w.S ∪ w.A) (1 + δ)) (hf : Test r F) :
    |Reverse.cut β ν (D ∪ K) F - Reverse.cut β ν D F| ≤ 3 * M * δ * average β (k - g) F := by
  refine promote hf (fun G hg hp hs => ?_)
  exact compare hν hd (fun e he =>
    ⟨w.patch_sub (w.patch e he).1, w.patch_sub (w.patch e he).2⟩)
    w.boundary w.outside w.avoids w.outer w.cut hM hδ (h₁.controls hν D)
    ((h₂.controls hν D).restrict Finset.subset_union_left)
    ((h₂.controls hν _).restrict Finset.subset_union_right) w.inside hg hp hs

/-- No further lower cutoff on the test radius is required once the
width and the gap meet the two scale constraints. -/
theorem estimate (ht : Current.BoundedTwist) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 0 < C ∧ ∃ J : ℕ,
        1 ≤ J ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ r : ℕ, ∀ f, Test r f →
      ∀ k : ℕ, r ≤ 2 * k → k ≤ r →
      ∀ g m : ℕ, 8 * g ≤ r → J ≤ m → J * m ≤ g →
      ∀ D K : Finset LatticeBond, D ⊆ Stiffness.Frozen.crossing (box (4 * k)) →
        K ⊆ Stiffness.Frozen.crossing (box (4 * k)) → Disjoint D K → Patch k g m K →
          |cut β ν (D ∪ K) f - cut β ν D f| ≤
            C * ((m : ℝ) / g) ^ ζ * average β (k - g) f := by
  obtain ⟨M,hM,hcut⟩ := inner_price ht
  obtain ⟨ζ,C,hζ,hC,J,hJ,hpatch⟩ := patch_price ht
  refine ⟨ζ, 3 * M * C, hζ, by positivity, J, by omega, ?_⟩
  intro β ν hν r f hf k hk hkr g m hg hm hgm D K hD hK hd hp
  have hg' : 128 ≤ g :=
    (hJ.trans (Nat.le_mul_of_pos_right J (by omega : 0 < m))).trans hgm
  obtain ⟨w⟩ := window hk hkr hg hg' hD hK hp
  have h := window_estimate w hν hd hM.le (by positivity : 0 ≤ C * ((m : ℝ) / g) ^ ζ)
    (hcut w (by omega) (by omega)) (hpatch w hm hgm) hf
  exact h.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece
end
