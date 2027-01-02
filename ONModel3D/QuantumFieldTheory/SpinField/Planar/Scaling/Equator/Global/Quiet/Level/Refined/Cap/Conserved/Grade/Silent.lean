module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Compatibility

/-! The kernel of all one-point readings is invariant under the angular generators and maps into the same kernel one energy level down. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l d : ℝ} {i j : Fin 3}
    {x y : Space G Δ} {a b : Fin 3} {n : ℕ} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


def silent (G : ScalarStressKernel 2 (Fin 2)) (Δ p : ℝ) :
    Submodule ℝ (level G Δ p) where
  carrier := {u | ∀ (l : Fin 1 → Fin 2) (x : Config 2 1), Good x →
    ⟪u.val,state G Δ l x⟫_ℝ = 0}
  zero_mem' := fun _ _ _ => inner_zero_left _
  add_mem' := fun {u v} hu hv l x hx => by
    rw [Submodule.coe_add,inner_add_left,hu l x hx,hv l x hx,add_zero]
  smul_mem' := fun c _ hu l x hx => by
    rw [Submodule.coe_smul,real_inner_smul_left,hu l x hx,mul_zero]

theorem mem_silent {u : level G Δ p} : u ∈ silent G Δ p ↔
    ∀ (l : Fin 1 → Fin 2) (x : Config 2 1), Good x → ⟪u.val,state G Δ l x⟫_ℝ = 0 :=
  Iff.rfl

include hc in
theorem silent_deriv {u : level G Δ p} (hu : u ∈ silent G Δ p)
    (l : Fin 1 → Fin 2) {x : Config 2 1} (hx : Good x) (v : Config 2 1) :
    ⟪u.val,fderiv ℝ (state G Δ l) x v⟫_ℝ = 0 := by
  have hd := (hasDerivAt_const (0:ℝ) u.val).inner ℝ
    (through (state_deriv hc l hx).differentiableAt v)
  rw [inner_zero_left,add_zero] at hd
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (ray_deriv x v).continuousAt.tendsto
  refine hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually hx.eventually] with t ht
  exact mem_silent.mp hu l _ ht

theorem silent_generator (h : i ≠ j) (u : level G Δ p) (hu : u ∈ silent G Δ p) :
    generator hc hb p h u ∈ silent G Δ p := by
  refine mem_silent.mpr fun l x hx => ?_
  rw [test_state hc hb h u l hx]
  exact silent_deriv hc hu l hx _

theorem silent_lower (hd : d-1=p) (u : level G Δ d) (hu : u ∈ silent G Δ d) (k : Fin 3) :
    descend hc hb d p hd u k ∈ silent G Δ p := by
  refine mem_silent.mpr fun l x hx => ?_
  rw [descend_apply,lower_state hc hb d p hd k u l hx]
  exact silent_deriv hc hu l hx _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Grade
end
