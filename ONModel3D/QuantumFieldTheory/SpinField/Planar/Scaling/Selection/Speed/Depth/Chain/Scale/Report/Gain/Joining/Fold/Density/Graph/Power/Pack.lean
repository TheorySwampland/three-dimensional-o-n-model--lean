module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Growth
import Mathlib.Tactic.Choose

/-! Collect all normalized prefixes into one bounded family. The fallback outside the common zeroth-order range is used at every degree simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Line (fee)
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {r ρ σ : ℝ}
    {J : Steps X} {a : ℤ} {j n s : ℕ}

def Available (l : Filter ℕ) (good : ℕ → Prop) (J : Steps X) : Prop :=
  ∀ {ρ σ : ℝ}, ρ ∈ Set.Ioo (0:ℝ) 1 → σ ∈ Set.Ioo (0:ℝ) 1 →
    ∃ U : Family ℕ X Grid, BoundedCoeff l U ∧ Scaled good ρ σ J U

theorem Available.slow {good : ℕ → Prop} (h : Available l good J) : Slow l good J := by
  intro n ρ σ hρ hσ
  obtain ⟨U,hU,hs⟩ := h hρ hσ
  refine ⟨fun s => ‖U s n‖,(hU n).norm_left,fun _ => norm_nonneg _,fun s hg a j => ?_⟩
  rw [← norm_smul_of_nonneg (fee_nonneg hρ hσ a j)]
  exact hs.bound s hg n a j

theorem pack {good : ℕ → Prop} (h : Slow l good J) : Available l good J := by
  intro ρ σ hρ hσ
  have he : ∀ n, Rate l good J n ρ σ := fun n => h n hρ hσ
  unfold Rate at he
  choose C hC hc hc' using he
  let V (s n : ℕ) (b : Axis) : X [×n]→L[ℝ] ℝ :=
    fee ρ σ b.1 b.2.2 • J b.1 b.2.2 s n
  have hV (s n : ℕ) (hs : good s) (b : Axis) : ‖V s n b‖ ≤ C n s := by
    exact (norm_smul_of_nonneg (fee_nonneg hρ hσ b.1 b.2.2) (J b.1 b.2.2 s n)).trans_le
      (hc' n s hs _ _)
  let U : Family ℕ X Grid :=
    fun s n => if hs : good s then grid (hc n s) (hV s n hs) else 0
  refine ⟨U,?_,fun s hs n x a j => ?_⟩
  · intro n
    refine (IsBigO.of_norm_le fun s => ?_).trans (hC n)
    unfold U
    split
    · exact grid_norm _ _
    · rw [norm_zero]
      exact hc n s
  · unfold U
    erw [dite_eq_left hs,grid_entry]
    rfl

theorem Available.run {r : ℝ} (h : Available l (Safe r J) J) (hr : 0 ≤ r) :
    Available l (Safe r J) (Power.run r J) := pack (growth hr h.slow)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
