module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Response
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Read the complete residual series on one marked state. Its scalar value is the true local response with the derivative of the physical chart subtracted at the same parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Acceleration.Start.Transfer.RealArc (sample)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (onChart)
open Residue (Expands)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {η θ b : Wide} {X : Finset Site} {B r u : ℝ}
    (D : Bare F u r X η θ B) (hf : 1 ≤ F.protect) (hu : u ≤ 1)
    (o : F.Tables) (y : ℝ → Table.Map F.Tone)

local notation "L₀" => slice hf hu o y r X η
local notation "V₀" => markedChart hf hu o y r X η
set_option maxHeartbeats 1200000

theorem slice_coeff (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0) (a : Wide) :
    slice hf hu o y r X η a = Arc.coeff 0 (markedChart hf hu o y r X η a) := by
  let g := lift hf hu r X η a
  have ha : AnalyticAt ℝ (markedChart hf hu o y r X η a) 0 :=
    (g.analyticAt _).comp hs
  exact ((Arc.expands hs).map g).unique (Arc.expands ha) (Filter.EventuallyEq.rfl)

theorem residual_series (hd : D.Natural) (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0)
    (h₁ : η.val < b.val) (h₂ : b.val ≤ θ.val) (w : Mark F u r X) :
    Expands (fun t => N.eval _ (Arc.kernel (marked D) b w t) (V₀ b t) -
      deriv (fun s => V₀ b s w) t)
      (fun m => residual (marked D) (L₀) b m w) := by
  have ha : AnalyticAt ℝ (V₀ b) 0 := ((lift hf hu r X η b).analyticAt _).comp hs
  have he := Arc.moving (D := marked D) (T := V₀) h₁.le h₂ ha w
  have hv := he.sub (Arc.measured ha (Table.eval w))
  have h : (fun m => residual (marked D) (L₀) b m w) = (fun m =>
      (∑ i ∈ range (m+1), N.eval _ ((marked D).run b i w) (Arc.coeff 0 (V₀ b) (m-i))) -
        ((m+1:ℕ):ℝ) * Arc.coeff 0 (V₀ b) (m+1) w) := by
    funext m
    rw [residual_apply (closed_natural (marked_closed D hd)) (slice_scaled hf hu o y D)
      h₁ h₂,slice_coeff hf hu o y hs]
  rw [h]
  simpa only [zero_add,Function.comp_def,Table.eval_apply] using! hv

theorem residual_price (hd : D.Natural) (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0)
    (h₁ : η.val < b.val) (h₂ : b.val ≤ θ.val) (w : Mark F u r X)
    {p k : ℝ} {g L : ℝ → ℝ} (hV : ∀ᶠ s : ℝ in 𝓝 0, p * V₀ b s w = k * g s)
    (hL : Arc.Answers (fun j => (marked D).run b j w) (V₀ b) p k 0 L) :
    Expands (fun t => k * (L t - deriv g t))
      (fun m => p * residual (marked D) (L₀) b m w) := by
  have he := residual_series D hf hu o y hd hs h₁ h₂ w
  filter_upwards [he,hV.eventually_nhds,hL,Arc.kernel_value (D := marked D) h₁.le h₂ w]
    with t ht h₀ h₃ h₄
  rw [zero_add] at h₃
  have hx : p * N.eval _ (Arc.kernel (marked D) b w t) (V₀ b t) = k * L t :=
    ((h₄ (V₀ b t)).mul_left p).unique (h₃.congr_fun fun i => mul_left_comm ..)
  have hy : (fun s => p * V₀ b s w) =ᶠ[𝓝 t] fun s => k * g s := h₀
  have hz := hy.deriv_eq
  rw [deriv_const_mul_field,deriv_const_mul_field] at hz
  have hh := ht.mul_left p
  rw [mul_sub,hx,hz,← mul_sub] at hh
  refine hh.congr_fun fun i => ?_
  simp only [smul_eq_mul]
  exact mul_left_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
