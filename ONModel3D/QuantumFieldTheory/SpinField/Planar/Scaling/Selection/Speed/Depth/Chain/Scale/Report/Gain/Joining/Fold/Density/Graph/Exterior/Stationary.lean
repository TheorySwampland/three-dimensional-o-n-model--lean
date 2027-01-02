module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay

/-! The full reference sequence has trivial bounded kernel. This applies to the transposed system with its additional vacuum unknown. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network
open Flow.Channel (rest coefficient)
open scoped Classical InnerProductSpace Topology _root_.Ring

variable {H κ : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype κ] {t : H →L[ℝ] H}
    {f : (κ → ℝ) →L[ℝ] H} {g : H →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {e : (Fin 1 → ℝ) →L[ℝ] H} {q : ℝ}
    {N : (κ → ℝ) →L[ℝ] Fin 1 → ℝ} {k : ℕ}

local notation "W₀" => (κ ⊕ Fin 1) → ℝ
local notation "K₀" => κ → ℝ
local notation "E₀" => Fin 1 → ℝ
local notation "R₀" => rest t f g D

variable [CompleteSpace H]

set_option maxHeartbeats 1600000 in
theorem trivial (h : Flow.Channel t f g D e q)
    (hp : ∀ x, 0 ≤ ⟪x,t x⟫_ℝ) (hN : Function.Surjective (N.comp (g.comp e)))
    (Y : ℤ → κ ⊕ Fin 1 → ℝ) (hy : ∀ n, ‖Y n‖ ≤ 1)
    (hz : ∀ n, HasSum (fun j => sequence N (coefficient t f g D) (vacuumStep t f g D e)
      j (Y (n+shift k j))) 0) (n : ℤ) : Y n = 0 := by
  let y (m : ℤ) := form (top (Y m))
  let z (m : ℤ) := form (bottom (Y m))
  let L := (form (κ := κ)).comp (top (κ := κ))
  have hb : ∃ C, ∀ m, ‖y m‖ ≤ C :=
    ⟨‖L‖,fun m => (L.le_opNorm (Y m)).trans (mul_le_of_le_one_right (norm_nonneg _) (hy m))⟩
  have hr := unique (k := k) (Y := y) (Z := z) h hp hN hb
    (fun j => top_equation _ _ _ j (hz j)) (fun j => bottom_equation _ _ _ j (hz j)) n
  have hu : top (Y n) = 0 := form_injective (hr.1.trans (map_zero _).symm)
  have hv : bottom (Y n) = 0 := form_injective (hr.2.trans (map_zero _).symm)
  funext i
  cases i with
  | inl i => exact congrFun hu i
  | inr i => exact congrFun hv i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
