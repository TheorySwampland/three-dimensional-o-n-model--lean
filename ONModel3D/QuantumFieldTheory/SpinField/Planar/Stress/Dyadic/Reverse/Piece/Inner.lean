module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Geometry
import Mathlib.Tactic.Linarith

/-! The cost of the inner cut is uniform even when the gap is much smaller
than the test radius. Cover the two observed sets at their own scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian WallGate
open scoped Topology

open Critical.Cut (crossing)
open Angle

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D J K : Finset LatticeBond}
  {A B S I : Finset Site} {F G : Observable} {M δ : ℝ}

theorem union_response {Ω : Finset Site} (hA : UniformCross Ω A I M)
    (hB : UniformCross Ω B I M) : UniformCross Ω I (A ∪ B) (2 * M) := by
  let U : Bool → Finset Site := fun b => if b then A else B
  have hs : ∀ i, U i ⊆ A ∪ B := by
    rintro (_ | _)
    · exact Finset.subset_union_right
    · exact Finset.subset_union_left
  have hc (x : Site) (hx : x ∈ A ∪ B) : ∃ i, x ∈ U i :=
    (Finset.mem_union.mp hx).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  have hb (i : Bool) : UniformCross Ω I (U i) M := by
    cases i
    · exact uniformCross_swap hB
    · exact uniformCross_swap hA
  simpa using uniformCross_cover U hs hc hb

theorem inner_price (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r k g m : ℕ} {D K : Finset LatticeBond} (w : Window r k g m D K),
      0 < r → 0 < g →
      Price (crossing (box (4 * (k - g)))) (box r ∪ w.S) C := by
  obtain ⟨M, _, h⟩ := Door.uniform_separated ht 2 zero_le_two
  refine ⟨Real.exp (2 * (2 * M)), Real.exp_pos _, ?_⟩
  intro r k g m D K w hr hg Ω o G E he hG hk a
  have h₁ := h (r / 2 : ℝ) (by positivity) 0 (box r) w.A
    (fun x hx => by rw [sub_zero]; linarith only [Critical.mem_box_norm.mp hx]) w.gap_inner Ω
  have h₂ := h g (by positivity) w.z w.S w.A
    (fun x hx => by linarith only [w.size x hx, Nat.cast_nonneg (α := ℝ) g]) w.gap_outer Ω
  have hd : Disjoint w.A (box r ∪ w.S) := by
    refine Finset.disjoint_left.mpr fun u hu hv => ?_
    rcases Finset.mem_union.mp hv with hv | hv
    · have h₀ := w.gap_inner _ hv _ hu
      rw [sub_self, norm_zero] at h₀
      exact (by positivity : 0 < (r : ℝ) / 2).not_ge h₀
    · have h₀ := w.gap_outer _ hv _ hu
      rw [sub_self, norm_zero] at h₀
      exact (by positivity : 0 < (g : ℝ)).not_ge h₀
  exact Door.marginal_linear o he hG (fun e hh => w.cut e (hk hh)) hd
    (union_response h₁ h₂) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece
end
