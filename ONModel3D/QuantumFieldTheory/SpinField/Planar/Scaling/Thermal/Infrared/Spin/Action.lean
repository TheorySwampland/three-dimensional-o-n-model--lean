module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin.Band

/-! Lie algebra of rotations on all lowest vectors of a bounded band.
The brackets are tested on smooth point states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l : ℝ} {i j : Fin 3}
    {x y : Space G Δ}
    {a b : Fin 3} {n : ℕ} {z : Config 2 n}

section

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

/-- Minus the plane velocity, in the orientation of the Gram generators. -/
def generator (p : ℝ) (h : i ≠ j) : primaryBand G Δ p →ₗ[ℝ] primaryBand G Δ p where
  toFun v := ⟨-angularVelocity G Δ i j v.val,
    (primaryBand G Δ p).neg_mem (velocity_primary hc hb h v.property)⟩
  map_add' u v := by
    have hd := fun (x : primaryBand G Δ p) =>
      velocity_deriv hc hb (transverse_bound hc hb) h (primary_iff.mp x.property).1
    have he := (hd (u+v)).unique (((hd u).fun_add (hd v)).congr_of_eventuallyEq
      (Eventually.of_forall fun θ => map_add (turn G Δ i j θ) u.val v.val))
    exact Subtype.ext ((congrArg Neg.neg he).trans (neg_add ..))
  map_smul' c v := by
    have hd := fun (x : primaryBand G Δ p) =>
      velocity_deriv hc hb (transverse_bound hc hb) h (primary_iff.mp x.property).1
    have he := (hd (c • v)).unique (((hd v).fun_const_smul c).congr_of_eventuallyEq
      (Eventually.of_forall fun θ => map_smul (turn G Δ i j θ) c v.val))
    exact Subtype.ext ((congrArg Neg.neg he).trans (smul_neg ..).symm)

theorem skew (h : i ≠ j) (u v : primaryBand G Δ p) :
    ⟪generator hc hb p h u,v⟫_ℝ = -⟪u,generator hc hb p h v⟫_ℝ := by
  have hd := fun (x : primaryBand G Δ p) =>
    velocity_deriv hc hb (transverse_bound hc hb) h (primary_iff.mp x.property).1
  have he := (hd u).inner ℝ (hd v)
  simp only [turn_inner hc h,turn_zero hc h] at he
  have hz := he.unique (hasDerivAt_const (0:ℝ) _)
  change ⟪-angularVelocity G Δ i j u.val,v.val⟫_ℝ =
    -⟪u.val,-angularVelocity G Δ i j v.val⟫_ℝ
  rw [inner_neg_left,inner_neg_right]
  linarith only [hz]

theorem test_state (h : i ≠ j) (u : primaryBand G Δ p) (r : Fin n → Fin 2) (hz : Good z) :
    ⟪(generator hc hb p h u).val,state G Δ r z⟫_ℝ = ⟪u.val,M G Δ r z i j⟫_ℝ := by
  have he := velocity_tangent hc hb (transverse_bound hc hb) h
    (primary_iff.mp u.property).1 (raw (hz.word r))
  rw [lift_raw,vector_eq_state,M₀,lin_raw] at he
  change ⟪-angularVelocity G Δ i j u.val,_⟫_ℝ = _
  rw [inner_neg_left]
  exact (congrArg Neg.neg he).trans (neg_neg _)

theorem second (h : i ≠ j) (h' : a ≠ b) (u : primaryBand G Δ p) (r : Fin n → Fin 2)
    (hz : Good z) :
    ⟪(generator hc hb p h (generator hc hb p h' u)).val,state G Δ r z⟫_ℝ =
      ⟪u.val, fderiv ℝ (fderiv ℝ (state G Δ r)) z (Stress.Insertion.Radial.angular z i j)
        (Stress.Insertion.Radial.angular z a b) +
        fderiv ℝ (state G Δ r) z
          (Stress.Insertion.Radial.angular (Stress.Insertion.Radial.angular z i j) a b)⟫_ℝ := by
  rw [test_state hc hb h _ r hz]
  let w := Stress.Insertion.Radial.angular z i j
  have h₁ := (hasDerivAt_const (0:ℝ) (generator hc hb p h' u).val).inner ℝ
    (through (state_deriv hc r hz).differentiableAt w)
  have h₂ := (hasDerivAt_const (0:ℝ) u.val).inner ℝ (angular_deriv hc r hz w a b)
  rw [inner_zero_left,add_zero] at h₁ h₂
  have ht : Tendsto (fun t : ℝ => z + t • w) (𝓝 0) (𝓝 z) := by
    simpa using (ray_deriv z w).continuousAt.tendsto
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually hz.eventually] with t hu
  exact test_state hc hb h' u r hu

theorem bracket (h : i ≠ j) (h' : a ≠ b) {k m : Fin 3} (h'' : k ≠ m)
    (he : ∀ {N : ℕ} (v : Config 2 N),
      Stress.Insertion.Radial.angular (Stress.Insertion.Radial.angular v i j) a b -
      Stress.Insertion.Radial.angular (Stress.Insertion.Radial.angular v a b) i j =
        Stress.Insertion.Radial.angular v k m)
    (u : primaryBand G Δ p) :
    generator hc hb p h (generator hc hb p h' u) -
      generator hc hb p h' (generator hc hb p h u) = generator hc hb p h'' u := by
  apply Subtype.ext
  apply inner_vector_ext
  intro w
  have hs := (state_smooth hc w.label w.good).isSymmSndFDerivAt (by simp)
  rw [Submodule.coe_sub,inner_sub_left,vector_eq_state,
    second hc hb h h' u w.label w.good,second hc hb h' h u w.label w.good,
    test_state hc hb h'' u w.label w.good,
    hs (Stress.Insertion.Radial.angular w.point i j) (Stress.Insertion.Radial.angular w.point a b),
    ← inner_sub_right,add_sub_add_left_eq_sub,← map_sub,he]
  rfl

def action (p : ℝ) : Angular (primaryBand G Δ p) where
  X := generator hc hb p (by decide : (0:Fin 3) ≠ 1)
  Y := generator hc hb p (by decide : (0:Fin 3) ≠ 2)
  Z := generator hc hb p (by decide : (1:Fin 3) ≠ 2)
  XY := bracket hc hb _ _ _ (by
    intro N v
    funext k t
    fin_cases t <;> norm_num [Stress.Insertion.Radial.angular,axis,Pi.single_apply])
  YZ := bracket hc hb _ _ _ (by
    intro N v
    funext k t
    fin_cases t <;> norm_num [Stress.Insertion.Radial.angular,axis,Pi.single_apply])
  ZX := bracket hc hb _ _ _ (by
    intro N v
    funext k t
    fin_cases t <;> norm_num [Stress.Insertion.Radial.angular,axis,Pi.single_apply])
  skewX := skew hc hb _
  skewY := skew hc hb _
  skewZ := skew hc hb _

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin
end
