module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Annular
import Mathlib.Tactic.NormNum

/-! Synthesis and readings for the finite table of a cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical
open Stress (magneticExtension)
open Equator.Rigid (normalizedKernel)
open Mobius.Table (Outside state state_tab tab clean_tab)
open Mobius.Table.Annular (kit)
open Eliminate (low realize realize_apply)
open ContinuousLinearMap (adjoint)
open scoped Ring InnerProductSpace

namespace Coordinate

variable {Q : FieldLaw 2} {Δ : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ 44)] (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    {a b : ℝ} (c : κ → Eliminate.Label a b →₀ ℝ) (d : κ → Outside →₀ ℝ)
    (hb : b ≤ Mobius.Table.unit/2)

include hb

theorem linearKit (hK : (magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ) :
    LinearKit (normalizedKernel Q) Δ (kit e c d)
      (synth e (realize e c Q Δ)) (read e (adjoint (realize e d Q Δ)))
      (dual e (realize e c Q Δ) (adjoint (realize e d Q Δ))) := by
  classical
  have hu : b ≤ 1 := hb.trans (by unfold Mobius.Table.unit; norm_num)
  refine ⟨fun i => clean_tab hu (c i),fun i => clean_tab (by norm_num) (d i),?_,?_,?_⟩
  · intro a
    change realize e c Q Δ ((chart e).symm a) = ∑ i, a i • state (normalizedKernel Q) Δ (tab (c i))
    rw [realize_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← component,ContinuousLinearEquiv.apply_symm_apply,state_tab hK hu]
  · intro x j
    have hb : realize e d Q Δ (e j) = state (normalizedKernel Q) Δ (tab (d j)) := by
      rw [realize_apply,state_tab hK (by norm_num)]
      simp only [orthonormal_iff_ite.mp e.orthonormal,ite_smul,one_smul,zero_smul,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change chart e (adjoint (realize e d Q Δ) x) j = ⟪state (normalizedKernel Q) Δ (tab (d j)),x⟫_ℝ
    rw [component,ContinuousLinearMap.adjoint_inner_right,hb]
  · intro i j
    rw [entry_apply]
    let D := ((adjoint (realize e d Q Δ)).comp (realize e c Q Δ))⁻¹ʳ
    change ⟪e i,D (e j)⟫_ℝ = chart e (D ((chart e).symm (Pi.single j 1))) i
    rw [single,component]

theorem small (i : κ) :
    (kit e c d).inner i ∈ Mobius.Table.Clean (Mobius.Ball 0 Mobius.Table.unit) :=
  Mobius.Table.clean_mono (Mobius.Table.inner_ball 0 Mobius.Table.unit)
    (clean_tab (r := Mobius.Table.unit) (hb.trans (by unfold Mobius.Table.unit; norm_num)) (c i))

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
