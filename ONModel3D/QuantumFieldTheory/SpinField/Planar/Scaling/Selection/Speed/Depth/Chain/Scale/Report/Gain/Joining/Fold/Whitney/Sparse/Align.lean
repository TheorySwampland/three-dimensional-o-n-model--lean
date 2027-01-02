module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Previous

/-! The order is fixed first. The same eventual tail then works for all translations and all small test directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg average)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Toll (evaluate)
open Magnetic.Word.Observation (scalar record Charge Budget)
open Meet.Reading (project)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s s' k : ℕ} {x x' : X}
    {M ε η α δ H : ℝ} {d N : ℕ}
open Filter Asymptotics Real
open Meet (PositiveScale depth window)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Topology

variable {l : Filter ℕ} {w a : ℕ → ℝ} {D C r : ℕ} {v : Site} {u : ℕ → X}
    {R : ℝ}

set_option maxHeartbeats 850000 in
theorem aligned [Nonempty A] (hw : PositiveScale l w) (hr : Depth.Reserve l w)
    (hn : (fun s => w (s+1)) =O[l] w) (hm : Moving l w U)
    (hu : Consistent U) (hc : Cylinders l w u U)
    (hR : 0 < R) (B D r : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ s in l, ∀ x, ‖x‖ ≤ R*w s → ‖u s+x‖ ≤ 1 → ‖x‖ ≤ 1 →
      Aligned U s (s+1) (depth (rootScale w) D s) k B (u s+x) x (rootScale w s^r) := by
  have ha := root_pos hw
  have hd := dominates hw (isBigO_refl _ _)
  filter_upwards [narrow hw ha hd hc hR B D (r+1)] with k hk
  have hv := portable hw (previous_pos hw hr) (previous_ge hw hr hn) hm B D k (r+1)
  filter_upwards [hk,portable hw ha hd hm B D k (r+1),(next_time hw hr).eventually hv,
    ha.pos,ha.zero.eventually_le_const (by norm_num : (0:ℝ)<1/3)]
    with s hs hp hq h₀ h₁ x hx hy hz i S I _ F hi hf
  refine (centered hu hs hp hq hy hz hx i F hi hf).trans ?_
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg h₀.le _) (by linarith only [h₁])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
