module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Touch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Deletion
import Mathlib.Tactic.Abel

/-! The one-site derivative removes the exterior expectation
of the touching perturbation. It is exactly the strong limit of the
corresponding differences of the entire finite-volume potentials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)
    (hh : Homogeneous q)

open StatisticalMechanics LocalTest

def touchMap (i : Site) : Module.End ℝ (regular hk) where
  toFun := touch hk hh i
  map_add' f g := by
    apply Subtype.ext
    simp only [touch,contribution_add,Submodule.coe_add]
    exact (norm_summable hk hh i f).of_norm.tsum_add (norm_summable hk hh i g).of_norm
  map_smul' a f := by
    apply Subtype.ext
    simp only [touch,contribution_smul,Submodule.coe_smul_of_tower,RingHom.id_apply]
    exact (norm_summable hk hh i f).of_norm.tsum_const_smul a

theorem split_limit (i : Site) (h : regular hk) :
    Tendsto (fun n => (split hk n i h).val) atTop (𝓝 (touch hk hh i h).val) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Lp.norm_def,Submodule.coe_sub,← toReal_eLpNorm,Nat.cast_ofNat] using
    split_tendsto hk hh i h 2 le_rfl

theorem outside_difference (n : ℕ) (i : Site) (h : regular hk) :
    (potential hk n h).val - condition q i (potential hk n h).val =
      (split hk n i h).val - condition q i (split hk n i h).val := by
  have ht := outside hk n i h
  rw [Submodule.coe_sub,map_sub] at ht
  calc
    _ = ((potential hk n h).val - (split hk n i h).val) + (split hk n i h).val -
        condition q i (potential hk n h).val := by rw [sub_add_cancel]
    _ = _ := by rw [← ht]; abel

theorem initial_fixed (i u : Site) (f : Hilbert q) :
    condition q i (atom hk 0 u f) = atom hk 0 u f := by
  have ha : atom hk 0 u f = atom hk 0 0 f := by
    apply Lp.ext
    refine (atom_ae hk 0 u f).trans (EventuallyEq.trans ?_ (atom_ae hk 0 0 f).symm)
    refine .of_forall fun x => congrArg (word hk 0 f) ?_
    funext j
    exact False.elim (notMem_empty j.val j.property)
  rw [ha,atom_origin,Sample.slice,Sample.localize_apply,Sample.projection]
  exact condition_expand (notMem_empty _) _

variable {hk} (e : Estimates hk)

def gradient (i : Site) : Module.End ℝ (regular hk) :=
  (1 - eliminate e i).comp (touchMap hk hh i)

theorem gradient_apply (i : Site) (h : regular hk) :
    (gradient hh e i h).val =
      (touch hk hh i h).val - condition q i (touch hk hh i h).val := rfl

theorem gradient_limit (i : Site) (h : regular hk) :
    Tendsto (fun n => (potential hk n h).val - condition q i (potential hk n h).val)
      atTop (𝓝 (gradient hh e i h).val) := by
  simp_rw [outside_difference,gradient_apply]
  have ht := split_limit hk hh i h
  exact ht.sub (((condition q i).continuous.tendsto _).comp ht)

theorem gradient_eq_zero (i : Site) (h : regular hk) :
    gradient hh e i h = 0 ↔ condition q i (touch hk hh i h).val = (touch hk hh i h).val := by
  rw [← Subtype.val_inj,gradient_apply,Submodule.coe_zero,sub_eq_zero,eq_comm]

theorem gradient_one (i : Site) : gradient hh e i ⟨_,regular_one e⟩ = 0 := by
  rw [gradient_eq_zero]
  unfold touch
  rw [ContinuousLinearMap.map_tsum _ (norm_summable hk hh i ⟨_,regular_one e⟩).of_norm]
  refine tsum_congr fun r => ?_
  rw [contribution,map_sum]
  refine sum_congr rfl fun u _ => ?_
  cases r with
  | zero => exact initial_fixed hk i u _
  | succ r =>
    simp only [atom,Tests.expand,table,word,slice_one,map_zero,zero_smul,sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
