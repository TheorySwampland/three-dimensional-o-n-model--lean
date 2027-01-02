module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Change.Product
import Mathlib.Tactic.Positivity

/-! Use the original signed budget once across all positions of the differentiated factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change

open Finset Real WordJet PowerSeries
open scoped Classical

variable {α β : Type} {P : Cut.Program α β} {u u' v v' : Cut.Slot α β → Direction}
    {k : ℕ} {K E δ Λ H a : ℝ}

theorem terms_change (h : P.Paid Λ (4*K) H) (hK : 1 ≤ K) (he : 0 ≤ E) (hd : 0 ≤ δ)
    (h₀ : ∀ i, ∀ z ∈ P.factors i, Rated (testNorm k a) (K^Cut.length z) E δ
      (u z) (u' z) (v z) (v' z)) :
    testNorm k a (terms P u v - terms P u' v') ≤ δ * E * exp (H*Λ) := by
  obtain ⟨n,V,hb,hv⟩ := h
  have hk := zero_le_one.trans hK
  have hh := Cut.Program.sum_bound (N := testNorm k a) (c := C) hb
    (fun x => by simp [testNorm]) (by positivity : 0 ≤ δ * E * (4*K)^(n+1))
    (product hb hK he hd h₀)
  rw [terms,terms,← sum_sub_distrib]
  simp only [← mul_sub]
  rw [mul_left_comm V (δ*E)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hv (mul_nonneg hd he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Change
end
