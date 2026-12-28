module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Refinement

/-! Finite angular readings are closed under addition and scalar
multiplication with no dependence on the lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Bin

open Split (Mask)
open Cross.Plane (State value agrees)

variable {S : Mask h} {m n : ℕ} (b : Bin S (Fin m)) (c : Bin S (Fin n))
  (U : Fin m → Exterior h) (V : Fin n → Exterior h)

def together (j : Fin (m*n)) : Exterior h :=
  let k := finProdFinEquiv.symm j
  ⟨(U k.1).val + (V k.2).val, fun _ _ he =>
    congrArg₂ (· + ·) ((U k.1).property he) ((V k.2).property he)⟩

def times (a : ℝ) (j : Fin m) : Exterior h :=
  ⟨a • (U j).val,fun _ _ he => congrArg (a • ·) ((U j).property he)⟩

theorem joint_value (σ : SpinConfiguration 2) :
    (b.joint c).sample (together U V) σ = b.sample U σ + c.sample V σ := by
  have he : (b.joint c).index σ = finProdFinEquiv (b.index σ,c.index σ) := rfl
  simp only [sample,together,he,Equiv.symm_apply_apply,ContinuousMap.add_apply]

theorem blend_add (x : State) :
    (b.joint c).blend (together U V) x = b.blend U x + c.blend V x := by
  apply Cross.Plane.embed.injective
  rw [map_add]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (Cross.Plane.embed (b.blend U x))
    (Cross.Plane.embed (c.blend V x)),(b.joint c).blend_ae (together U V) x,
    b.blend_ae U x,c.blend_ae V x] with σ he ha hb hc
  rw [he,Pi.add_apply,ha,hb,hc,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,joint_value,add_mul]

theorem blend_scale (x : State) (a : ℝ) :
    b.blend (times U a) x = a • b.blend U x := by
  apply Cross.Plane.embed.injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul a (Cross.Plane.embed (b.blend U x)),
    b.blend_ae (times U a) x,b.blend_ae U x] with σ he ha hb
  rw [he,Pi.smul_apply,ha,hb,Pi.mul_apply,Pi.mul_apply,smul_eq_mul,← mul_assoc]
  rfl

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
