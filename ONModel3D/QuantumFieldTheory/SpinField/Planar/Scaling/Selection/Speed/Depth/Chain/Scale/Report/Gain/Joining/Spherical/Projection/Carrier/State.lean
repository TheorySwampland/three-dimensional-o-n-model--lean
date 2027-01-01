module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Port
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Store a local reading together with its spherical representative
and a third component of mixed graphs. A bounded change of the first
coordinate makes the retained projection independent of the cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

abbrev State (E G : Type) := (E × G) × G

def regular : State E G →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E G).comp (ContinuousLinearMap.fst ℝ (E × G) G)

def picture : State E G →L[ℝ] G :=
  (ContinuousLinearMap.snd ℝ E G).comp (ContinuousLinearMap.fst ℝ (E × G) G)

def mixed : State E G →L[ℝ] G := ContinuousLinearMap.snd ℝ (E × G) G

def total : State E G →L[ℝ] G := picture + mixed

def pure : E →L[ℝ] State E G := ((1 : E →L[ℝ] E).prod 0).prod 0

def place : G →L[ℝ] State E G := (0 : G →L[ℝ] E × G).prod 1

section
omit [NormedSpace ℝ E] [NormedSpace ℝ G]

theorem estimate (x : State E G) (h : ‖x.1.1‖ ≤ C)
    (hi : ‖x.1.2‖ ≤ C) (hm : ‖x.2‖ ≤ C) : ‖x‖ ≤ C := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le (max_le h hi) hm

theorem first (x : State E G) : ‖x.1.1‖ ≤ ‖x‖ :=
  (norm_fst_le x.1).trans (norm_fst_le x)

theorem second (x : State E G) : ‖x.1.2‖ ≤ ‖x‖ :=
  (norm_snd_le x.1).trans (norm_fst_le x)

theorem third (x : State E G) : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x

end

theorem total_norm : ‖(total : State E G →L[ℝ] G)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ two_pos.le fun x => ?_
  change ‖x.1.2+x.2‖ ≤ _
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add (second x) (third x))

theorem place_norm (x : G) : ‖place (E := E) x‖ = ‖x‖ := by
  change ‖((0:E × G),x)‖ = _
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]

theorem pure_norm (x : E) : ‖pure (G := G) x‖ = ‖x‖ := by
  change ‖((x,(0:G)),(0:G))‖ = _
  simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]

variable (L : G →L[ℝ] E)

def encode : State E G →L[ℝ] State E G :=
  ((regular + L.comp mixed).prod picture).prod mixed

theorem encode_apply (x : State E G) : encode L x = ((x.1.1 + L x.2,x.1.2),x.2) := rfl

theorem encode_norm : ‖encode L‖ ≤ 1 + ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [encode_apply,add_mul,one_mul]
  apply estimate
  · exact (norm_add_le _ _).trans (add_le_add (first x) (L.le_opNorm_of_le (third x)))
  · exact (second x).trans (le_add_of_nonneg_right (by positivity))
  exact (third x).trans (le_add_of_nonneg_right (by positivity))

def shear : State E G ≃L[ℝ] State E G where
  toLinearMap := (encode L).toLinearMap
  invFun := encode (-L)
  left_inv x := by simp [encode_apply]
  right_inv x := by simp [encode_apply]
  continuous_toFun := (encode L).continuous
  continuous_invFun := (encode (-L)).continuous

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
