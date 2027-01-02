module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Memory
import Mathlib.Tactic.Abel

/-! Collect the same-delay contributions of the two columns into a single kernel. The template column takes one more inward step than the point column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network.Flow
open Channel (rest)
open scoped InnerProductSpace Topology

variable {H K W V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K}
    {e : W →L[ℝ] H} {N : K →L[ℝ] W} {q : ℝ}

variable (t f g D e N)

def source : K × W →L[ℝ] H :=
  (t.comp (f.comp D)).comp (ContinuousLinearMap.fst ℝ K W) -
    ((rest t f g D).comp e).comp (ContinuousLinearMap.snd ℝ K W)

def initial : K × W →L[ℝ] K × W :=
  let a := ContinuousLinearMap.fst ℝ K W
  let b := ContinuousLinearMap.snd ℝ K W
  (a + (g.comp e).comp b).prod (N.comp a)

def kernel : ℕ → K × W →L[ℝ] K × W
  | 0 => initial g e N
  | j+1 => -((ContinuousLinearMap.inl ℝ K W).comp
      (g.comp (((rest t f g D)^j).comp (source t f g D e))))

local notation "R" => rest t f g D

theorem source_apply (x : K × W) :
    source t f g D e x = t (f (D x.1)) - R (e x.2) := rfl

theorem initial_apply (x : K × W) : initial g e N x = (x.1 + g (e x.2),N x.1) := rfl

theorem kernel_zero (x : K × W) :
    kernel t f g D e N 0 x = (x.1 + g (e x.2),N x.1) := rfl

theorem kernel_succ (j : ℕ) (x : K × W) :
    kernel t f g D e N (j+1) x =
      (g ((R^(j+1)) (e x.2)) - Channel.coefficient t f g D j x.1,0) := by
  change -(g ((R^j) (source t f g D e x)),(0:W)) = (_,0)
  rw [source_apply,map_sub,map_sub,pow_succ,mul_apply_eq_comp]
  exact Prod.ext (neg_sub _ _) neg_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
