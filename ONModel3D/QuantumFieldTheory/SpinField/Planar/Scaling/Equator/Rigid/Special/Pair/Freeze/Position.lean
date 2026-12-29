module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor

/-! The mirror displacement and the two physical secants at mesh one over n. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical Filter Stress Stress.Fixed.Construction
open QFTInfra.Foundation QFTInfra.CFT
open scoped Topology

variable {n : ℕ → ℕ} {h ρ : ℝ}

private theorem rounded (hn : Tendsto n atTop atTop) (hh : 0 < h) :
    Tendsto (fun i => (Response.mesh (n i)).val * ⌊h * n i⌋₊) atTop (𝓝 h) := by
  refine ((tendsto_nat_floor_mul_div_atTop hh.le).comp
    (tendsto_natCast_atTop_atTop.comp hn)).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,Response.mesh_val hi,div_eq_inv_mul]

private theorem physical_step (a : Spacing) (r : ℕ) (j : Fin 3) :
    position a (stride r j) = (a.val * r) • axis j := by
  funext l
  by_cases hl : l = j
  · subst l
    simp [position,stride,axis]
  simp [position,stride,axis,hl]

theorem step_limit (hn : Tendsto n atTop atTop) (hh : 0 < h) (j : Fin 3) :
    Tendsto (fun i => position (Response.mesh (n i)) (stride ⌊h*n i⌋₊ j)) atTop
      (𝓝 (h • axis j)) := by
  simp only [physical_step]
  exact (rounded hn hh).smul_const _

theorem reflected_limit (hn : Tendsto n atTop atTop) (hh : 0 < h) (j : Fin 3) :
    Tendsto (fun i => position (Response.mesh (n i)) (flip (stride ⌊h*n i⌋₊ j))) atTop
      (𝓝 (sign j • (h • axis j))) := by
  refine ((step_limit hn hh j).const_smul (sign j)).congr fun i => ?_
  funext l
  by_cases hl : l = j
  · subst l
    by_cases hj : j = 2 <;>
      simp [position,stride,flip,Displacement.Odd.Parity.point,Displacement.Odd.Parity.axial,sign,hj]
  simp [position,stride,flip,Displacement.Odd.Parity.point,Displacement.Odd.Parity.axial,hl]

theorem wall_limit (hn : Tendsto n atTop atTop) (hρ : 0 < ρ) :
    Tendsto (fun i => position (Response.mesh (n i)) (stride (2*⌊ρ*n i⌋₊) 2)) atTop
      (𝓝 (Pi.single 2 (2*ρ) : Point 2)) := by
  have hs : (2*ρ) • axis 2 = (Pi.single 2 (2*ρ) : Point 2) := by
    funext l
    simp [axis,Pi.single_apply,mul_ite]
  rw [← hs]
  refine (((rounded hn hρ).const_mul 2).smul_const (axis 2)).congr fun i => ?_
  rw [physical_step,Nat.cast_mul,Nat.cast_ofNat,mul_left_comm]

theorem add_limit {v w : ℕ → Site} {x y : Point 2}
    (hv : Tendsto (fun i => position (Response.mesh (n i)) (v i)) atTop (𝓝 x))
    (hw : Tendsto (fun i => position (Response.mesh (n i)) (w i)) atTop (𝓝 y)) :
    Tendsto (fun i => position (Response.mesh (n i)) (v i + w i)) atTop (𝓝 (x+y)) := by
  refine (hv.add hw).congr fun i => ?_
  funext j
  simp [position,mul_add]

theorem sub_limit {v w : ℕ → Site} {x y : Point 2}
    (hv : Tendsto (fun i => position (Response.mesh (n i)) (v i)) atTop (𝓝 x))
    (hw : Tendsto (fun i => position (Response.mesh (n i)) (w i)) atTop (𝓝 y)) :
    Tendsto (fun i => position (Response.mesh (n i)) (v i - w i)) atTop (𝓝 (x-y)) := by
  refine (hv.sub hw).congr fun i => ?_
  funext j
  simp [position,mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
