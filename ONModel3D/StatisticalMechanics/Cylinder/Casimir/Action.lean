module

public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Operator
public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Tensor
public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Existence

/-! The infinitesimal action of each internal type, obtained from
its occurrence in a finite tensor power. The formula is valid for
every equivariant tensor map, including noninjective ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir

open Finset
open scoped InnerProductSpace Matrix

variable {N d : ℕ+} {i j : Fin N} {R : Action N d} {c c' : ℝ}

theorem regular_type (hR : IsType R) : Regular R :=
  regular (Degree.exists_degree hR).choose_spec

def D (hR : IsType R) (i j : Fin N) : Module.End ℂ (Carrier d) :=
  (regular_type hR).generator i j

theorem hasDerivAt_rot (hR : IsType R) (h : i ≠ j) (v : Carrier d) :
    HasDerivAt (fun t => R (rot h t) v) (D hR i j v) 0 :=
  (regular_type hR).orbit h v

theorem hasDerivAt_time (hR : IsType R) (h : i ≠ j) (v : Carrier d) (s : ℝ) :
    HasDerivAt (fun t => R (rot h t) v) (D hR i j (R (rot h s) v)) s :=
  (regular_type hR).generator_deriv h v s

theorem D_self (hR : IsType R) (i : Fin N) : D hR i i = 0 :=
  (regular_type hR).generator_self i

theorem D_swap (hR : IsType R) (i j : Fin N) : D hR j i = -D hR i j :=
  (regular_type hR).generator_swap i j

theorem transform (hR : IsType R) (g : GroupO N) (i j : Fin N) :
    R g⁻¹ * D hR i j * R g = ∑ a, g.val i a • ∑ b, g.val j b • D hR a b :=
  (regular_type hR).transform g i j

theorem intertwine_deriv {J : Type} [Fintype J] [DecidableEq J]
    (hR : IsType R) (h : i ≠ j)
    (F : Carrier d →ₗ[ℂ] Tensor N J) (hF : ∀ g v, F (R g v) = rotate g (F v))
    (v : Carrier d) (p : J → Fin N) :
    F (D hR i j v) p = ∑ a, ∑ k, (gen i j (p a) k : ℂ) * F v (Function.update p a k) :=
  (regular_type hR).intertwine h F hF v p

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir
end
