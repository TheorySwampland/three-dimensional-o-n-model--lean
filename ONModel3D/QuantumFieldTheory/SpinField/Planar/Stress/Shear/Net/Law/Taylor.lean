module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Plan

/-! The three terms of the local expansion of a stream velocity
have uniform bounds for all physical centres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Scaling.Transformation.Similarity
open Critical.Interaction (Reconstructs)
open QFTInfra.WightmanAxiom (JointDistribution)
open Matrix

namespace Taylor

variable {I A : Type} [MeasurableSpace A] {D : A → Table I}
    {μ : FieldLaw 2} {x : Point 2} {r c B M C L : ℝ} {ψ : RealTest}

def field (ψ : RealTest) := Response.Flux.field (Response.velocity ψ)

structure Smooth (ψ : RealTest) (C L : ℝ) : Prop where
  strain : ∀ x i j, |Stress.strain (Response.velocity ψ) x i j| ≤ C
  positive : 0 < C
  regular : Response.Flux.Regular (field ψ) L

theorem smooth (hψ : HasCompactSupport ⇑ψ) : ∃ C L, Smooth ψ C L := by
  have hc := Response.velocity_compact hψ
  have he := strain_isWindow hc
  have hb (q : Fin 3 × Fin 3) :
      ∃ D : ℝ, ∀ x, |Stress.strain (Response.velocity ψ) x q.1 q.2| ≤ D := by
    have ht : HasCompactSupport (fun x => Stress.strain (Response.velocity ψ) x q.1 q.2) :=
      he.1.comp_left (g := fun T : Tensor => T q.1 q.2) rfl
    obtain ⟨D,hD⟩ := ht.exists_bound_of_continuous (he.2.2 q.1 q.2).continuous
    exact ⟨D,fun x => by simpa only [Real.norm_eq_abs] using hD x⟩
  choose D hD using hb
  obtain ⟨C,hC⟩ := Finite.exists_le D
  obtain ⟨L,hL⟩ := Response.Flux.regular (Response.Flux.field_smooth _)
    (Response.Flux.field_compact hc)
  refine ⟨|C|+1,L,fun x i j => ?_,by positivity,hL⟩
  exact (hD (i,j) x).trans ((hC _).trans ((le_abs_self C).trans (le_add_of_nonneg_right one_pos.le)))

def weights (D : A → Table I) (ψ : RealTest) (h : ℝ) (x : Point 2) :
    Fin 3 → A → Weight I :=
  ![affine D (Stress.strain (Response.velocity ψ) x),
    correction D (Response.Flux.quadratic (field ψ) x) h x,
    correction D (Response.Flux.remainder (field ψ) x) h x]

def coefficient (C L : ℝ) : Fin 3 → ℝ :=
  ![180*C,50000*(24*L)*2^(1+3:ℕ),50000*(24*L)*2^(2+3:ℕ)]

theorem Smooth.coefficient_pos (hs : Smooth ψ C L) (j : Fin 3) : 0 < coefficient C L j := by
  have := hs.positive
  have := hs.regular.pos
  fin_cases j <;> simp [coefficient] <;> positivity

theorem Smooth.valid (hs : Smooth ψ C L) (d : Design μ D x r c B M) {h : ℝ}
    (hh : 0 < h) (j : Fin 3) :
    ValidPlan μ D x r c B M (coefficient C L j * (h*M)^j.val) (weights D ψ h x j) := by
  have := hs.regular.pos
  have := d.scale
  fin_cases j
  · change ValidPlan μ D x r c B M (180*C*(h*M)^0) _
    rw [pow_zero,mul_one]
    exact d.affine_bound hs.positive.le (hs.strain x)
  · exact d.correction_plan hh (by positivity : 0 ≤ 24*L)
      (Response.Root.smooth_quadratic _ _) (hs.regular.quadratic_bound x (by positivity))
  · exact d.correction_plan hh (by positivity : 0 ≤ 24*L)
      (Response.Root.smooth_remainder hs.regular.smooth _) (hs.regular.remainder_bound x (by positivity))

variable [Fintype I] {N : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {P : Measure A} [IsProbabilityMeasure P]

theorem Smooth.symmetry (hs : Smooth ψ C L) (d : Design μ D x r c B M) (hp : Covariant P D x)
    (hm : RegularLaw μ) (hw : Reconstructs μ N W) (ho : Critical.Interaction.OrthogonalLaw μ)
    {h : ℝ} (hh : 0 < h) (f g : RealTest) (t : ℝ) (j : Fin 3) :
    Symmetry hm.products x f g j (plan μ P D M t (weights D ψ h x j)) := by
  fin_cases j
  · exact hp.affine_symmetry d hm hw ho t f g ψ
  · exact hp.quadratic_symmetry d hm hw ho hs.regular.smooth (h := h) (hs.valid d hh 1) t f g
  · exact (hs.valid d hh 2).remainder_symmetry hm ho d.colored P t f g

end Taylor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
