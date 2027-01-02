module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.SameKernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Labelled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Trim

/-! Match the original connected activities, including their paid bound and the truncation to the actual finite box. -/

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

open Acceleration.Bundle (Sheet)
open Joining.Precision.Count (Connected)
open Joining.Precision.Circuit (seed trim labels mem_labels trim_at seed_entry)

variable {H δ K : ℝ} {T : Finset Site}
    (I : Bare.Rooted F (r*(1/2+δ)) r H η θ K) (C L : ℝ)
    (E : Bare F (r*(1/2+δ)) r X η θ B)
    (R : Source F (r*(1/2+δ)) r θ (Sheet Site V))
    (J₀ : A → V →L[ℝ] Space F (r/2) r {0}) (U₀ W₀ : A → Space F (r/2) r {0})
    (e : Sheet Site V)

omit [Fintype A] in
theorem billed (hX : X ⊆ T) (hx : Connected H X)
    (he : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i w,
      (I.atSupport X hx).visit a i w = E.visit a i w) :
    trim (labels H T) (seed (I.entries C L R J₀ U₀ W₀ t e)) X =
      Seed.activity E R (Seed.along J₀) (fun _ => U₀) (fun _ => W₀) t e := by
  rw [trim_at (mem_labels.mpr ⟨hX,hx⟩),seed_entry _ hx]
  exact same_activity (I.paid C L X hx) R e (Seed.along J₀) (fun _ => U₀) (fun _ => W₀) t E he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
