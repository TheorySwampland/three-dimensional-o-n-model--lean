module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Word

/-! The positions of the child cubes can vary with the block.
Their common scale makes the norm of the transport uniformly
bounded, so convergence of the input tensor suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (loss)

def cost (F : Frame κ) (η : Wide) (n : ℕ) (p : Flow.Pattern) :=
  Real.exp η.val * ∏ _ : Fin p.size, (scale F n).val^(-Letter.Period.Magnetic.Placement.loss F η.val)

theorem cost_nonneg (F : Frame κ) (η : Wide) (n : ℕ) (p : Flow.Pattern) :
    0 ≤ cost F η n p :=
  (mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ =>
    Real.rpow_pos_of_pos (scale F n).property _)).le

def wordGraph (h : Room F u η γ) (p : Flow.Pattern) (r : ℝ) (m j n : ℕ)
    (y : Fin 2 → Mass F u) : Mass F u :=
  if b : Fits F u r m j n p then b.layout.product η h.fit.one h.upper (y ∘ p.color)
  else 0

variable (h : Room F u η γ)

theorem word_le (p : Flow.Pattern) (y : Fin 2 → Mass F u) :
    ‖wordGraph h p r m j n y‖ ≤ cost F η n p * ∏ i, ‖y (p.color i)‖ := by
  unfold wordGraph
  split
  · rename_i b
    exact b.layout.product_bound η h.fit.one h.upper (y ∘ p.color)
  rw [norm_zero]
  exact mul_nonneg (cost_nonneg _ _ _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

variable {ι : Type} {l : Filter ι}

theorem word_limit (p : Flow.Pattern) (M : ι → ℕ) (r : ℝ) (j n : ℕ)
    {w : ι → Fin 2 → Mass F u} {v : Fin 2 → Mass F u}
    (hw : ∀ c, Tendsto (fun i => w i c) l (𝓝 (v c))) :
    Tendsto (fun i => wordGraph h p r (M i) j n (w i) -
      wordGraph h p r (M i) j n v) l (𝓝 0) := by
  let T := N.tensor (Local F u) p.size
  have ht : Tendsto T (𝓝 (v ∘ p.color)) (𝓝 (T (v ∘ p.color))) := T.cont.tendsto (v ∘ p.color)
  have hv : Tendsto (fun i => T (w i ∘ p.color) - T (v ∘ p.color)) l (𝓝 0) := by
    have hu : Tendsto (fun i => w i ∘ p.color) l (𝓝 (v ∘ p.color)) :=
      tendsto_pi_nhds.mpr fun a => hw (p.color a)
    simpa only [Function.comp_apply,sub_self] using (ht.comp hu).sub_const (T (v ∘ p.color))
  have hc := hv.norm.const_mul (cost F η n p)
  rw [norm_zero,mul_zero] at hc
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hc
  by_cases b : Fits F u r (M i) j n p
  · rw [wordGraph,wordGraph,dite_eq_left b,dite_eq_left b]
    let P := b.layout.move η h.fit.one h.upper
    change ‖P (T (w i ∘ p.color)) - P (T (v ∘ p.color))‖ ≤ _
    rw [← map_sub]
    exact P.le_of_opNorm_le (b.layout.norm_move_le η h.fit.one h.upper) _
  rw [wordGraph,wordGraph,dite_eq_right b,dite_eq_right b,sub_self,norm_zero]
  exact mul_nonneg (cost_nonneg _ _ _ _) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
