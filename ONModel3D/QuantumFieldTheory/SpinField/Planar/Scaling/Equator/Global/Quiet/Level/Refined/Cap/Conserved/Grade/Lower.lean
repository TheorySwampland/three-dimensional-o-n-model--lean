module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Action

/-! Pack the three lowering maps into one linear map from an exact energy layer to the triple one degree below. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l d : ℝ} {i j : Fin 3}
    {x y : Space G Δ} {a b : Fin 3} {n : ℕ} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


variable (d p : ℝ) (hd : d-1=p)
include hc hb hd in
theorem down (k : Fin 3) (u : level G Δ d) :
    ∃ v : level G Δ p, Lowers k u.val v.val := by
  obtain ⟨v,_,hv⟩ := band_lowers hc hb ((mem.mp u.property).band) k
  exact ⟨⟨v,mem.mpr (hd ▸ hv.eigen hc hb (mem.mp u.property))⟩,hv⟩

def lower (k : Fin 3) : level G Δ d →ₗ[ℝ] level G Δ p where
  toFun u := (down hc hb d p hd k u).choose
  map_add' u v := by
    refine Subtype.ext ((down hc hb d p hd k (u+v)).choose_spec.unique ?_)
    intro f
    rw [Submodule.coe_add,inner_add_left,(down hc hb d p hd k u).choose_spec,
      (down hc hb d p hd k v).choose_spec,Submodule.coe_add,inner_add_left]
  map_smul' a u := by
    refine Subtype.ext ((down hc hb d p hd k (a • u)).choose_spec.unique ?_)
    intro f
    rw [RingHom.id_apply,Submodule.coe_smul,real_inner_smul_left,
      (down hc hb d p hd k u).choose_spec,Submodule.coe_smul,real_inner_smul_left]

theorem lowers (k : Fin 3) (u : level G Δ d) :
    Lowers k u.val (lower hc hb d p hd k u).val :=
  (down hc hb d p hd k u).choose_spec

theorem lower_state (k : Fin 3) (u : level G Δ d) (r : Fin n → Fin 2) (hz : Good z) :
    ⟪(lower hc hb d p hd k u).val,state G Δ r z⟫_ℝ = ⟪u.val,P G Δ r z k⟫_ℝ := by
  have he := (lowers hc hb d p hd k u).vector (hz.word r)
  rw [vector_eq_state] at he
  exact he

def descend : level G Δ d →ₗ[ℝ] Triple.Space (level G Δ p) where
  toFun u := WithLp.toLp 2 (fun k => lower hc hb d p hd k u)
  map_add' u v := PiLp.ext fun k => map_add (lower hc hb d p hd k) u v
  map_smul' a u := PiLp.ext fun k => map_smul (lower hc hb d p hd k) a u

theorem descend_apply (u : level G Δ d) (k : Fin 3) :
    descend hc hb d p hd u k = lower hc hb d p hd k u := rfl

theorem lowest {u : level G Δ d} (hu : descend hc hb d p hd u = 0) :
    u.val ∈ Primary G Δ d := by
  refine ⟨mem.mp u.property,fun k f => ?_⟩
  have he := lowers hc hb d p hd k u f
  rw [← descend_apply,hu] at he
  exact he.symm.trans (inner_zero_left _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade
end
