module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Opening

/-! The restricted choice formula uses exactly the labels of the finite packet experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration Turn
open Cluster (Scheme)
open Draw (choices Covers)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ q : ℝ}
    {m a : ℕ} (g : Scheme F u r H δ m a) (η : Wide)

theorem packet_labels (hH : 0 ≤ H) (U : ℕ → Finset Site) (N : ℕ) :
    labels H (U N) = Translation.Packet.labels H U N := by
  ext X
  rw [mem_labels]
  constructor
  · exact fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1,Register.connected h.2⟩
  intro h
  exact ⟨mem_powerset.mp (mem_filter.mp h).1,Translation.Packet.piece_connected hH h⟩

variable {U : ℕ → Finset Site} {N : ℕ} {x : ℕ → Bundle.Pair F u r}

theorem supported_layers
    (h : Supported q (U 0) (x 0).1)
    (hv : ∀ j < N, ∀ i, (x j).1.1 i = 0 → (x j).2 i = 0)
    (hl : ∀ j < N, ∀ Y S, Covers m H Y S → Y.Nonempty →
      Bundle.view F u r (q^2) Y (x (j+1)).1 =
        ∑ e : ↥(choices m H S Y), Draw.selected g η q (x j) e)
    (hU : ∀ j < N, ∀ i ∈ U j, Block.index 0 m i ∈ U (j+1)) :
    (∀ j ≤ N, Supported q (U j) (x j).1) ∧
    (∀ j < N, ∀ Y, Bundle.view F u r (q^2) Y (x (j+1)).1 =
      ∑ e : ↥(choices m H (labels H (U j)) Y), Draw.selected g η q (x j) e) := by
  have hs (j : ℕ) (hj : j ≤ N) : Supported q (U j) (x j).1 := by
    induction j with
    | zero => exact h
    | succ j ih =>
      exact supported_step g η (ih (Nat.le_of_succ_le hj)) (hv j hj) (hl j hj) (hU j hj)
  exact ⟨hs,fun j hj => restrict_layer g η (hs j hj.le) (hv j hj) (hl j hj)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
