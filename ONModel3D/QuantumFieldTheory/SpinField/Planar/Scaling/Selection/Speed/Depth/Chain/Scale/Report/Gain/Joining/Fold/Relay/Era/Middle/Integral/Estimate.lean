module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Product

/-! Pass from an actual sum to the coefficient integrals of its fixed-cell readings, including the cells lost on each side of the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Network Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Lag.Puncture
open Lag.Puncture.Tile (address tiles)
open scoped Classical Topology

variable {a R : ℝ} {T : Set (Point 2)} {z : Point 2} {S : Finset Site}
    {v : Point 2 → ℤ} {g : Point 2 → ℝ}


open PowerSeries WordJet
open Lag.Puncture.Tile (Fits)
variable {k q : ℕ} {B ε δ : ℝ} {U : Finset Site}
    {f : Site → Direction} {G : Point 2 → Direction}

def integrate (T : Set (Point 2)) (G : Point 2 → Direction) : Direction :=
  PowerSeries.mk fun i => ∫ x in T, coeff i (G x)

theorem coefficient (T : Set (Point 2)) (G : Point 2 → Direction) (i : ℕ) :
    coeff i (integrate T G) = ∫ x in T, coeff i (G x) := by
  rw [integrate,coeff_mk]

theorem estimate (hfit : Fits a z U T ε B δ)
    (hg : ∀ q ≤ k, IntegrableOn (fun x => coeff q (G x)) T)
    (h : ∀ x ∈ T ∪ tiles a z U, ∀ q ≤ k,
      let A := (a^3)⁻¹*coeff q (f (address a z x))
      |A - coeff q (G x)| ≤ ε ∧ |A| + ε ≤ B) (hε : 0 ≤ ε) :
    testNorm k 1 ((∑ i ∈ U, f i) - integrate T G) ≤ ((k:ℝ)+1)*δ := by
  refine Actual.Ancestor.Insert.of_coeff (fun q hq => ?_)
  rw [map_sum,coefficient]
  refine hfit (fun i => coeff q (f i)) (fun x => coeff q (G x))
    (hg q hq) ?_ ?_ ?_
  · exact fun x hx => (h x (Or.inl hx.2) q hq).1
  · exact fun x hx => (le_add_of_nonneg_right hε).trans (h x (Or.inr hx.1) q hq).2
  intro x hx
  obtain ⟨h₁,h₂⟩ := h x (Or.inl hx.1) q hq
  have ht := abs_sub_le (coeff q (G x)) ((a^3)⁻¹ * coeff q (f (address a z x))) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at ht
  exact ht.trans ((add_le_add h₁ le_rfl).trans ((add_comm ..).trans_le h₂))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
