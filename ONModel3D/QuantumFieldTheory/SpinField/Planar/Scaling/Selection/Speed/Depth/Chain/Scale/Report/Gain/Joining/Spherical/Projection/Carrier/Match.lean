module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Variable.Rule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An aligned family of graph transfers on all children satisfies
the singleton hypotheses for the weighted ladder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

open Atlas Tower Projection.Orientation
open QFTInfra.Foundation (Point)

variable {n b : ℕ} {μ k K c γ H : ℝ}
    {x : Sheet (State E G) k (n*b)} {y : Sheet (State E G) k n}
    {A : x.V →L[ℝ] y.V}
    {q : E →L[ℝ] U} {s : U →L[ℝ] E} {T : Point 2 → E →L[ℝ] E}

def rule (D : Cell n → Cell.Digit b → State E G →L[ℝ] State E G)
    (hs : ∀ u : Cell n, ∀ i : Cell.Digit b, ∀ v : State E G,
      A (x.c.inject ℝ x.G {u.child i} (x.u.pack (u.child i) v)) =
        y.c.inject ℝ y.G {u} (y.u.pack u (D u i v)))
    (hw : ∀ u i, Aligned q s (T (offset μ u (u.child i))) (D u i)
      (offset μ u (u.child i)) ((b:ℝ)^(-γ)) c H)
    (hC : H ≤ C) (hK : 4*H ≤ K) :
    Variable.Rule x y A μ γ c C K (coordinate q) (insert s) (fun z => lift G (T z)) where
  localMap := D
  send := hs
  high u i w hw' := ((hw u i).high w hw').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (norm_nonneg _))
  read u i v := congrArg q ((hw u i).read v)
  cost u i hz v := ((hw u i).cost hz v).trans
    (mul_le_mul_of_nonneg_right (show 2*H ≤ K/2 by linarith only [hK]) (norm_nonneg _))

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
