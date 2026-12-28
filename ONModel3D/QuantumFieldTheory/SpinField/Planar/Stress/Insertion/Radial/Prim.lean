module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Weak

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Pass the translation Gram identity to a weak primary. Only compressed
operators are extended. The dilation and rotation on the uncompressed side
are tested directly on the original dense algebraic domain. -/

open WardFlux

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d t : ℝ} {q : Fin 3 → Space G Δ}

section
variable (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)

def raised (ht : UnitRadius t) (i : Fin 3) : Space G Δ →L[ℝ] Space G Δ :=
  extend ((P₀ G Δ i).comp (shrink Δ ht))

def lowered (ht : UnitRadius t) (i : Fin 3) : Space G Δ →L[ℝ] Space G Δ :=
  extend ((K₀ G Δ i).comp (shrink Δ ht))

end

theorem raised_lift (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (i : Fin 3) (p : Raw) :
    raised G Δ ht.radius i (lift G Δ p) = P₀ G Δ i (shrink Δ ht.radius p) :=
  (P_controlled hc hb hu ht i).eq p

theorem lowered_lift (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (i : Fin 3) (p : Raw) :
    lowered G Δ ht.radius i (lift G Δ p) = K₀ G Δ i (shrink Δ ht.radius p) :=
  (K_controlled hc hb hu ht i).eq p

theorem lowered_adjoint (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (i : Fin 3) (p : Raw) (x : Space G Δ) :
    ⟪lowered G Δ ht.radius i x, lift G Δ p⟫_ℝ = ⟪extend (S G Δ t) x,P₀ G Δ i p⟫_ℝ := by

  refine (dense_lift G Δ).induction_on
    (p := fun z => ⟪lowered G Δ ht.radius i z, lift G Δ p⟫_ℝ =
      ⟪extend (S G Δ t) z,P₀ G Δ i p⟫_ℝ)
    x (isClosed_eq (by fun_prop) (by fun_prop)) (fun u => ?_)
  rw [lowered_lift hc hb hu ht, adjoint₀' hc, lift_shrink, (S_controlled hc hb ht.radius).eq]

theorem lowered_zero (h : WeakVector G Δ d q)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (i a : Fin 3) :
    lowered G Δ ht.radius i (q a) = 0 := by
  apply inner_lift_ext
  intro p
  rw [lowered_adjoint hc hb hu ht, weak_eigen h hc hb ht.radius, real_inner_smul_left,
    weak_P h, mul_zero, inner_zero_left]

theorem gram_first (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (i j : Fin 3) (p : Raw) (x : Space G Δ) :
    ⟪raised G Δ ht.radius i x, P₀ G Δ j p⟫_ℝ =
      ⟪lowered G Δ ht.radius j x, K₀ G Δ i p⟫_ℝ +
      (if i = j then 2 else 0) * ⟪extend (S G Δ t) x, D₀ G Δ p⟫_ℝ -
      2 * ⟪extend (S G Δ t) x, M₀ G Δ i j p⟫_ℝ := by
  refine (dense_lift G Δ).induction_on
    (p := fun z => ⟪raised G Δ ht.radius i z, P₀ G Δ j p⟫_ℝ =

      ⟪lowered G Δ ht.radius j z, K₀ G Δ i p⟫_ℝ +
      (if i = j then 2 else 0) * ⟪extend (S G Δ t) z, D₀ G Δ p⟫_ℝ -
      2 * ⟪extend (S G Δ t) z, M₀ G Δ i j p⟫_ℝ)
    x (isClosed_eq (by fun_prop) (by fun_prop)) (fun u => ?_)
  rw [raised_lift hc hb hu ht,lowered_lift hc hb hu ht, gram₀ hc,
    lift_shrink, (S_controlled hc hb ht.radius).eq]

theorem weak_gram (h : WeakVector G Δ d q)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (i j : Fin 3) (x : Space G Δ) :
    ⟪raised G Δ ht.radius i (q i), raised G Δ ht.radius j x⟫_ℝ =
      Real.exp (d * Real.log t) *
        ((if i = j then 2 else 0) * d * ⟪q i,extend (S G Δ t) x⟫_ℝ -
          2 * ⟪spinAction q i i j, extend (S G Δ t) x⟫_ℝ) := by
  refine (dense_lift G Δ).induction_on
    (p := fun z => ⟪raised G Δ ht.radius i (q i), raised G Δ ht.radius j z⟫_ℝ =
      Real.exp (d * Real.log t) *
        ((if i = j then 2 else 0) * d * ⟪q i,extend (S G Δ t) z⟫_ℝ -
          2 * ⟪spinAction q i i j, extend (S G Δ t) z⟫_ℝ))
    x (isClosed_eq (by fun_prop) (by fun_prop)) (fun u => ?_)

  rw [raised_lift hc hb hu ht, gram_first hc hb hu ht, lowered_zero h hc hb hu ht,
    inner_zero_left,zero_add,weak_eigen h hc hb ht.radius,
    real_inner_smul_left,real_inner_smul_left, weak_D h, weak_M h, lift_shrink,
    (S_controlled hc hb ht.radius).eq]
  ring

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
