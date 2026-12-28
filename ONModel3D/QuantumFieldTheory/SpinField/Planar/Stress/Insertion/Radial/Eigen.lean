module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Exact radial energies and the associated primary subspace. An
eigenvector is tested by the bounded dilations at all scales. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

def Eigen (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) (x : Space G Δ) : Prop :=
  ∀ t : ℝ, UnitRadius t → flow G Δ t x = t^d • x

theorem Eigen.band (h : Eigen G Δ d x) : x ∈ Band G Δ d := by
  refine ⟨fun t => t^(-d) • x, ⟨?_,‖x‖,?_⟩,?_⟩
  · intro s t hs ht
    rw [map_smul,h s hs,smul_smul,Real.mul_rpow hs.1.le ht.1.le,Real.rpow_neg hs.1.le,
      mul_comm, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hs.1 _).ne']
  · intro t ht
    rw [norm_smul_of_nonneg (Real.rpow_nonneg ht.1.le _),mul_comm]
  · simp only [Real.one_rpow,one_smul]

theorem Eigen.turn (h : Eigen G Δ d x) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hij : i ≠ j) (θ : ℝ) :
    Eigen G Δ d (Radial.turn G Δ i j θ x) := by
  intro r hr
  rw [← turn_flow hc hb hr hij, h r hr,map_smul]

theorem Eigen.velocity (h : Eigen G Δ d x) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hij : i ≠ j) :
    Eigen G Δ d (angularVelocity G Δ i j x) := by
  have hv := velocity_deriv hc hb (transverse_bound hc hb) hij h.band
  intro r hr

  have he := (flow G Δ r).hasFDerivAt.comp_hasDerivAt 0 hv
  exact he.unique ((hv.fun_const_smul (r^d)).congr_of_eventuallyEq
    (Eventually.of_forall fun θ => h.turn hc hb hij θ r hr))

theorem Eigen.weak (h : Eigen G Δ d x) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (f : Raw) :
    ⟪x,D₀ G Δ f⟫_ℝ = d * ⟪x,lift G Δ f⟫_ℝ := by
  have he := (hasDerivAt_const (1:ℝ) x).inner ℝ (S_deriv_one hc f)
  rw [inner_zero_left,add_zero] at he
  have hr : HasDerivAt (fun t : ℝ => t^d * ⟪x,lift G Δ f⟫_ℝ)
      (d * ⟪x,lift G Δ f⟫_ℝ) 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).rpow_const (p := d) (Or.inl one_ne_zero)).mul_const
      ⟪x,lift G Δ f⟫_ℝ
  refine tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope_left_right.mp he).1
    ((hasDerivAt_iff_tendsto_slope_left_right.mp hr).1.congr' ?_)
  have ht : ∀ᶠ t in 𝓝[<] (1:ℝ), 0<t :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds one_pos)
  filter_upwards [ht,self_mem_nhdsWithin] with t ht ht'
  have hu : UnitRadius t := ⟨ht,(show t < 1 from ht').le⟩
  rw [slope_def_field,slope_def_field,S_one,Real.one_rpow,one_mul,
    ← flow_lift hc hb hu,← flow_symm hc hb hu,h t hu,real_inner_smul_left]

def Primary (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) : Submodule ℝ (Space G Δ) where
  carrier := {x | Eigen G Δ d x ∧ Lowest x}
  zero_mem' :=
    ⟨fun _ _ => by rw [map_zero,smul_zero], fun _ _ => inner_zero_left _⟩
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨fun t ht => by rw [map_add,ha t ht,hb t ht,smul_add],
      fun i f => by rw [inner_add_left,ha' i f,hb' i f,zero_add]⟩
  smul_mem' := by
    rintro c a ⟨ha,ha'⟩
    exact ⟨fun t ht => by rw [map_smul,ha t ht,smul_comm],
      fun i f => by rw [real_inner_smul_left,ha' i f,mul_zero]⟩

theorem primary_mem : x ∈ Primary G Δ d ↔ Eigen G Δ d x ∧ Lowest x := Iff.rfl

theorem primary_le_band (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) :
    Primary G Δ d ≤ Band G Δ d :=
  fun _ hx => (primary_mem.mp hx).1.band

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
