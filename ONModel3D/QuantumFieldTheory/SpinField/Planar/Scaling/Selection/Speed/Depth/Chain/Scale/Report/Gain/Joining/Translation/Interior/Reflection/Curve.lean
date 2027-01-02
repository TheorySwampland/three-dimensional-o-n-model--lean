module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Sample

/-! A real germ built only from ordinary two-point readings and the measured inverse matrix. Its definition uses neither the source position nor an order of differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection

open Network Network.Flow
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Selection.Letter.Period.Magnetic.Short.Free.Fields (pairAt)
open Selection.Letter.Period.Magnetic.Insertion (depth)
open Acceleration.Start.Contact (raw)
open scoped Classical

variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Frame κ} {o : F.Tables} {T : Tuning κ} {W : Flow.Family → ℝ} {r : ℕ}
    {O : Flow.Family} {x : Point 2} {s : Spacing}

def pairCurve (η : Wide) (o : F.Tables) (ξ : (Fin r → ℝ) → Table.Map F.Tone)
    (γ : ℝ → Fin r → ℝ) (hf : Fit F) (h : Units F O x s) (l : Fin O.1) (t : ℝ) : ℝ :=
  raw F o η (ξ ∘ γ) t (pairAt (separation h hf.pos l) (depth O l) s) /
    raw F o η (ξ ∘ γ) t (Network.Flow.Frame.couple s s)

def multiplierCurve (η : Wide) (ξ : (Fin r → ℝ) → Table.Map F.Tone)
    (γ : ℝ → Fin r → ℝ) (S : F.Solvable τ T r o W) (hf : Fit F)
    (h : Units F O x s) (i j : κ) (t : ℝ) : ℝ :=
  (∏ l, pairCurve η o ξ γ hf h l t) * S.twin.form (raw F o η (ξ ∘ γ) t) (i,j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
