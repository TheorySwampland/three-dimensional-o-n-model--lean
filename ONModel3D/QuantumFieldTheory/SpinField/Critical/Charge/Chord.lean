module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.AxisPlane
public import Mathlib.Topology.UnitInterval

/-! Orthogonal projection onto a chord of the unit ball. The parameter
runs from the positive endpoint to the negative one so that the axial
coordinate of a rotor is exactly one minus twice the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open Set
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Chord (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  base : E
  axis : E
  unit : ‖axis‖ = 1
  orth : ⟪base,axis⟫_ℝ = 0
  inside : ‖base‖ < 1

namespace Chord

variable (c : Chord E)

def radius := Real.sqrt (1 - ‖c.base‖ ^ 2)
def along (t : ℝ) : E := c.base + t • c.axis
def project (x : E) : E := c.along ⟪c.axis,x⟫_ℝ
def height (u : ℝ) : ℝ := c.radius * (1 - 2*u)
def param (u : ℝ) : E := c.along (c.height u)

theorem radius_pos : 0 < c.radius := by
  apply Real.sqrt_pos.mpr
  nlinarith [c.inside,norm_nonneg c.base]

theorem radius_sq : c.radius ^ 2 = 1 - ‖c.base‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [c.inside,norm_nonneg c.base])

theorem norm_along_sq (t : ℝ) : ‖c.along t‖ ^ 2 = ‖c.base‖ ^ 2 + t ^ 2 := by
  rw [along,norm_add_sq_real,real_inner_smul_right,c.orth,norm_smul,c.unit,Real.norm_eq_abs]
  simp [sq_abs]

theorem norm_param_sq (u : ℝ) :
    1 - ‖c.param u‖ ^ 2 = c.radius ^ 2 * 4 * u * (1-u) := by
  rw [param,c.norm_along_sq,height,mul_pow,c.radius_sq]
  ring

theorem param_mem {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    c.param u ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _) zero_le_one]
  have h := c.norm_param_sq u
  have h0 := hu.1
  have h1 := sub_nonneg.mpr hu.2
  have hp : 0 ≤ c.radius ^ 2 * 4 * u * (1-u) := by positivity
  linarith

def point (u : unitInterval) : ↥(Metric.closedBall (0 : E) 1) :=
  ⟨c.param u.val,c.param_mem u.property⟩

@[fun_prop] theorem continuous_along : Continuous c.along := by unfold along; fun_prop
@[fun_prop] theorem continuous_project : Continuous c.project := by unfold project; fun_prop
@[fun_prop] theorem continuous_height : Continuous c.height := by unfold height; fun_prop
@[fun_prop] theorem continuous_param : Continuous c.param := c.continuous_along.comp c.continuous_height
@[fun_prop] theorem continuous_point : Continuous c.point :=
  (c.continuous_param.comp continuous_subtypeVal).subtype_mk _

end Chord

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial (EuclideanSpace ℝ ι)]
    {C : Set (EuclideanSpace ℝ ι)}

theorem Flat.chord (h : Flat C) (hn : C.Nonempty) (hs : C ⊆ Metric.ball 0 1) :
    ∃ c : Chord (EuclideanSpace ℝ ι), ∀ z ∈ C, c.project z = z := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨q,hq,hd⟩ := h.direction hx
  let p := x - ⟪q,x⟫_ℝ • q
  have ho : ⟪p,q⟫_ℝ = 0 := by
    unfold p
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      hq,real_inner_comm x q]
    ring
  have hp : ‖p‖ < 1 := by
    have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hs hx
    have he : p + ⟪q,x⟫_ℝ • q = x := sub_add_cancel _ _
    have hlt := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hx'
    rw [← he,norm_add_sq_real,real_inner_smul_right,ho] at hlt
    nlinarith [sq_nonneg ‖⟪q,x⟫_ℝ • q‖]
  refine ⟨⟨p,q,hq,ho,hp⟩,?_⟩
  intro z hz
  obtain ⟨t,ht⟩ := hd z hz
  have he := congrArg (fun u => ⟪q,u⟫_ℝ) ht
  simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hq,one_pow,mul_one] at he
  change x - ⟪q,x⟫_ℝ • q + ⟪q,z⟫_ℝ • q = z
  rw [sub_eq_add_neg,add_assoc,← sub_eq_neg_add,
    ← sub_smul,he,← ht,add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
