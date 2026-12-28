module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Turn

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Coordinate turns on a primary space. The generator for the positive
Euclidean angle is minus the infinitesimal Mᵢⱼ on point coordinates. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}


def motion (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (d : ℝ) (h : i ≠ j) (t : ℝ) : Primary G Δ d →ₗ[ℝ] Primary G Δ d where
  toFun v := ⟨turn G Δ i j (-t) v.val, primary_turn hc hb h _ v.property⟩
  map_add' v w := Subtype.ext (map_add _ v.val w.val)
  map_smul' c v := Subtype.ext (map_smul _ c v.val)

def rotationSpeed (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : i ≠ j) (v : Primary G Δ d) : Primary G Δ d :=
  ⟨-angularVelocity G Δ i j v.val, (Primary G Δ d).neg_mem (primary_velocity hc hb h v.property)⟩

theorem motion_velocity (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : i ≠ j) (v : Primary G Δ d) :
    HasDerivAt (fun s => motion hc hb d h s v) (rotationSpeed hc hb h v) 0 := by
  have hd := velocity_deriv hc hb (transverse_bound hc hb) h
    (primary_le_band _ _ _ v.property)
  have he := hd.scomp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg neg_zero.symm
  rw [neg_smul,one_smul] at he
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_subtype_rng]
  exact (hasDerivAt_iff_tendsto_slope_zero.mp he)

def J (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (d : ℝ) (h : i ≠ j) : Primary G Δ d →ₗ[ℝ] Primary G Δ d where
  toFun := rotationSpeed hc hb h
  map_add' v w := by
    have hd := (motion_velocity hc hb h v).fun_add (motion_velocity hc hb h w)
    exact (motion_velocity hc hb h (v+w)).unique
      (hd.congr_of_eventuallyEq (Eventually.of_forall fun θ => map_add _ v w))
  map_smul' c v := by
    have hd := (motion_velocity hc hb h v).fun_const_smul c
    exact (motion_velocity hc hb h (c • v)).unique
      (hd.congr_of_eventuallyEq (Eventually.of_forall fun θ => map_smul _ c v))

def primaryTurn (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (d : ℝ) (h : i ≠ j) : Stress.Visible.Spin.Turn (J hc hb d h) where
  move := motion hc hb d h
  zero v := Subtype.ext (by
    change turn G Δ i j (-0) v.val = v.val
    rw [neg_zero,turn_zero hc h])
  add a b v := Subtype.ext (by
    change turn G Δ i j (-(a+b)) v.val = turn G Δ i j (-a) (turn G Δ i j (-b) v.val)
    rw [neg_add,turn_add hc h])
  isometry _ _ _ := turn_inner hc h _ _ _
  velocity v := motion_velocity hc hb h v

theorem J_skew (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : i ≠ j) (u v : Primary G Δ d) :
    ⟪J hc hb d h u,v⟫_ℝ = -⟪u,J hc hb d h v⟫_ℝ := by

  let T := primaryTurn hc hb d h
  have he := (T.velocity u).inner ℝ (T.velocity v)
  simp only [T.isometry,T.zero] at he
  have hz := he.unique (hasDerivAt_const (0:ℝ) _)
  linarith only [hz]

theorem J_test (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : i ≠ j) (u : Primary G Δ d) (f : Raw) :
    ⟪(J hc hb d h u).val,lift G Δ f⟫_ℝ = ⟪u.val, M₀ G Δ i j f⟫_ℝ := by
  change ⟪-angularVelocity G Δ i j u.val,_⟫_ℝ = _
  rw [inner_neg_left,velocity_tangent hc hb (transverse_bound hc hb) h
    (primary_le_band _ _ _ u.property) f, neg_neg]

theorem J_state (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : i ≠ j) (u : Primary G Δ d) {n : ℕ} (l : Fin n → Fin 2)
    {z : Config 2 n} (hz : Good z) :
    ⟪(J hc hb d h u).val,state G Δ l z⟫_ℝ = ⟪u.val,M G Δ l z i j⟫_ℝ := by
  have he := J_test hc hb h u (raw (hz.word l))
  rw [lift_raw, vector_eq_state, M₀, lin_raw] at he
  exact he

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
