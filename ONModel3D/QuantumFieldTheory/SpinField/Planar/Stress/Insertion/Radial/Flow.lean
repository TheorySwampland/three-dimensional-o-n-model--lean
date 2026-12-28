module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Semigroup

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! The full radial contraction semigroup on the completed real magnetic
space. Every formula is deduced first on point words. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ}

def flow (G : ScalarStressKernel 2 (Fin 2)) (Δ t : ℝ) : Space G Δ →L[ℝ] Space G Δ :=
  extend (S G Δ t)

theorem flow_lift (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (p : Raw) : flow G Δ t (lift G Δ p) = S G Δ t p :=
  (S_controlled hc hb ht).eq p

theorem flow_vector (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (x : Word) : flow G Δ t (vector G Δ x) = orbit G Δ t x :=
  (flow_lift hc hb ht (raw x)).trans (S_raw _ _ _ _)

theorem flow_one (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (x : Space G Δ) : flow G Δ 1 x = x := by
  refine (dense_lift G Δ).induction_on (p := fun u => flow G Δ 1 u = u)
    x (isClosed_eq (by fun_prop) continuous_id) fun p => ?_
  rw [flow_lift hc hb unit_one,S_one]

theorem flow_contract (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (x : Space G Δ) : ‖flow G Δ t x‖ ≤ ‖x‖ := by
  refine (dense_lift G Δ).induction_on (p := fun u => ‖flow G Δ t u‖ ≤ ‖u‖)
    x (isClosed_le (by fun_prop) continuous_norm) fun p => ?_
  rw [flow_lift hc hb ht]
  exact S_contract hc hb ht p

theorem flow_mul (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (hs : UnitRadius s) (x : Space G Δ) :
    flow G Δ t (flow G Δ s x) = flow G Δ (t*s) x := by
  refine (dense_lift G Δ).induction_on
    (p := fun u => flow G Δ t (flow G Δ s u) = flow G Δ (t*s) u)
    x (isClosed_eq (by fun_prop) (by fun_prop)) fun p => ?_
  rw [flow_lift hc hb hs,← lift_shrink G Δ hs,flow_lift hc hb ht,
    S_shrink G Δ hs ht.1,flow_lift hc hb (ht.mul hs)]

theorem flow_symm (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (x y : Space G Δ) :
    ⟪flow G Δ t x,y⟫_ℝ = ⟪x,flow G Δ t y⟫_ℝ := by
  refine (dense_lift G Δ).induction_on
    (p := fun u => ⟪flow G Δ t u,y⟫_ℝ = ⟪u,flow G Δ t y⟫_ℝ)
    x (isClosed_eq (by fun_prop) (by fun_prop)) fun p => ?_
  refine (dense_lift G Δ).induction_on
    (p := fun v => ⟪flow G Δ t (lift G Δ p),v⟫_ℝ = ⟪lift G Δ p,flow G Δ t v⟫_ℝ)
    y (isClosed_eq (by fun_prop) (by fun_prop)) fun q => ?_
  rw [flow_lift hc hb ht,flow_lift hc hb ht,S_symm hc ht]

theorem flow_inner (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (hs : UnitRadius s) (x y : Space G Δ) :
    ⟪flow G Δ t x,flow G Δ s y⟫_ℝ = ⟪x,flow G Δ (t*s) y⟫_ℝ := by
  rw [flow_symm hc hb ht,flow_mul hc hb ht hs]

theorem UnitRadius.sqrt (ht : UnitRadius t) : UnitRadius (Real.sqrt t) :=
  ⟨Real.sqrt_pos.mpr ht.1, (Real.sqrt_le_left zero_le_one).mpr (by simpa using ht.2)⟩

theorem flow_norm_sq (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (x : Space G Δ) :
    ‖flow G Δ (Real.sqrt t) x‖^2 = ⟪x,flow G Δ t x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, flow_inner hc hb ht.sqrt ht.sqrt,
    Real.mul_self_sqrt ht.1.le]

theorem flow_nonneg (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (x : Space G Δ) : 0 ≤ ⟪x,flow G Δ t x⟫_ℝ := by
  rw [← flow_norm_sq hc hb ht]
  exact sq_nonneg _

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
