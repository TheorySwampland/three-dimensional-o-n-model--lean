module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Response

/-! Exchange symmetry of the true chart on a nontrivial real arc implies symmetry of its derivative, with no law postulated off the arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)

open Joining.Translation.Reversal.Origin (Displays onChart initial_sum)
variable {a b : Wide}
    (hA : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (y : ℝ → Table.Map F.Tone)
    (ha : η.val < b.val) (hb : b.val < θ.val)
local notation "D₀" => marked D
set_option maxHeartbeats 1100000

open Joining.Translation.Reversal.Origin (onChart)
open Acceleration.Start.Transfer.RealArc (sample)

variable {D}

open Network.Flow.Mark.Tree (nodes)
open Joining.Translation.Reversal.Direct.Stack (Symmetric)
variable (D : Bare F u r X η θ B)

theorem derivative_symmetric {f : ℝ → Table.Map (Fiber F u r X)} {l : Filter ℝ}
    [l.NeBot] (hl : l ≤ 𝓝[≠] (0:ℝ)) (hf : AnalyticAt ℝ f 0)
    (hs : ∀ᶠ t in l, Symmetric b (f t)) : Symmetric b (deriv f 0) := by
  intro x z hx
  let p := fun w : Fiber F u r X => Slot.price F b.val w.val
  have ha (w : Fiber F u r X) :
      AnalyticAt ℝ (fun t => p w * f t w) 0 :=
    analyticAt_const.mul (((Table.eval w).analyticAt _).comp hf)
  have hd (w : Fiber F u r X) : HasDerivAt (fun t => p w * f t w)
      (p w * deriv f 0 w) 0 :=
    ((Table.eval w).hasFDerivAt.comp_hasDerivAt _ hf.differentiableAt.hasDerivAt).const_mul _
  have he : (fun t => p x * f t x) =ᶠ[𝓝 0] (fun t => p z * f t z) :=
    ((ha x).frequently_eq_iff_eventually_eq (ha z)).mp
      ((show Tendsto id l (𝓝[≠] (0:ℝ)) from tendsto_id.mono_left hl).frequently
        (hs.mono fun _ h => h x z hx).frequently)
  exact (hd x).unique ((hd z).congr_of_eventuallyEq he)

def respondsSymmetrically (b : Wide) : Prop :=
  ∀ f : Table.Map (Fiber F u r X), Symmetric b f →
    ∀ x z : Fiber F u r X, nodes x.val = nodes z.val →
      Slot.price F b.val x.val * N.eval _ (D.run b 0 x) (N.pre Prod.snd measurable_snd f) =
        Slot.price F b.val z.val * N.eval _ (D.run b 0 z) (N.pre Prod.snd measurable_snd f)

theorem response_symmetric {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] (0:ℝ))
    (hd : D.Natural) (h₀ : y 0 = F.slice o η.width) (hy : AnalyticAt ℝ y 0)
    (h₁ : η.val < b.val) (h₂ : b.val < θ.val) (hr : respondsSymmetrically D b)
    (hf : Symmetric b (onChart hA hu r X η b o y 0))
    (hs : ∀ᶠ t in l, Symmetric b (onChart hA hu r X η b o y t)) :
    Symmetric b (discrepancyTable hA hu o y D b) := by
  intro x z hx
  have hh := derivative_symmetric hl (onChart_analytic hA hu o y r X η b h₀ hy) hs x z hx
  rw [response_value _ _ _ _ _ hd h₀ hy h₁ h₂,response_value _ _ _ _ _ hd h₀ hy h₁ h₂,
    mul_sub,mul_sub,hh,hr _ hf x z hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
