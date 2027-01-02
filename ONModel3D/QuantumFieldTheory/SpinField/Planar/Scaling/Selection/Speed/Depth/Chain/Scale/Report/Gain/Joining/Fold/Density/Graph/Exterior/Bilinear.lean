module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Array
import Mathlib.Tactic.Positivity

/-! A pointwise bounded bilinear map on the integer axis gives a bounded map into the space of signed arrays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network Resolve
open scoped Classical

variable {X E V U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {C γ : ℝ}

variable (f : ℤ → U →L[ℝ] V →L[ℝ] E) (hC : 0 ≤ C) (hf : ∀ n x y,
  ‖f n x y‖ ≤ C * ‖x‖ * ‖y‖)

def double (a : ℕ → ℤ) : U →L[ℝ] V →L[ℝ] Flow.Seq E :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y => Flow.Seq.of (fun i => f (a i) x y) _
      (fun i => hf (a i) x y))
      (fun x z y => Flow.Seq.ext fun i => by
        change f (a i) (x+z) y = f (a i) x y + f (a i) z y
        rw [map_add,_root_.add_apply])
      (fun c x y => Flow.Seq.ext fun i => by
        change f (a i) (c • x) y = c • f (a i) x y
        rw [map_smul,_root_.smul_apply])
      (fun x y z => Flow.Seq.ext fun i => map_add (f (a i) x) y z)
      (fun c x y => Flow.Seq.ext fun i => map_smul (f (a i) x) c y)) C fun x y =>
        Flow.Seq.norm_of (by positivity) (fun i => hf (a i) x y)

def array₂ : U →L[ℝ] V →L[ℝ] Both E :=
  let p := double f hC hf (fun j => j)
  let q := double f hC hf (fun j => -(j:ℤ))
  LinearMap.mkContinuous
    ⟨⟨fun x => (p x).prod (q x),fun x y => ContinuousLinearMap.ext fun z => by
      simp only [map_add,_root_.add_apply,ContinuousLinearMap.prod_apply,Prod.mk_add_mk]⟩,
      fun c x => ContinuousLinearMap.ext fun z => by
        simp only [map_smul,_root_.smul_apply,ContinuousLinearMap.prod_apply,Prod.smul_mk,
          RingHom.id_apply]⟩
    C fun x => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
      rw [Prod.norm_def]
      exact max_le (Flow.Seq.norm_of (by positivity) (fun i => hf i x y))
        (Flow.Seq.norm_of (by positivity) (fun i => hf (-(i:ℤ)) x y))

theorem array₂_read (x : U) (y : V) (n : ℤ) :
    branch n (array₂ f hC hf x y) = f n x y := by
  change branch n (double f hC hf (fun j => j) x y,
    double f hC hf (fun j => -(j:ℤ)) x y) = _
  cases n with
  | ofNat i => rw [branch_nat]; rfl
  | negSucc i => rw [branch_neg]; rfl

theorem array₂_matched (x : U) (y : V) : matched (array₂ f hC hf x y) := by
  change f (-(0:ℤ)) x y = f 0 x y
  rw [neg_zero]

theorem array₂_bound : ‖array₂ f hC hf‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [Prod.norm_def]
  exact max_le (Flow.Seq.norm_of (by positivity) (fun i => hf i x y))
    (Flow.Seq.norm_of (by positivity) (fun i => hf (-(i:ℤ)) x y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
