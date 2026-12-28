module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Antipodal

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! The orthogonal remainder keeps both the internal and the spatial
symmetries of the initial local probe. -/

open NonGaussian Scaling Fixed
open WardFlux.Single
open Stress.Visible.Spin
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {U : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B p q δ : ℝ}
    {G F : ScalarStressKernel 2 (Fin 2)} {c : Part}
    {T W : Family (Primary G Δ 3)} {x : Space G Δ}

variable {n : ℕ} {y : Config 2 n}

theorem not_balanced_odd (l : Fin n → Fin 2) (h : Odd n) : ¬Balanced l := by
  intro he
  have hc := congrArg₂ (· * ·) (he 0) (he 1)
  rw [← Finset.prod_mul_distrib,one_mul] at hc
  have hu (i : Fin n) :
      (if l i = 0 then (-1:ℝ) else 1) * (if l i = 1 then (-1:ℝ) else 1) = -1 := by
    rcases (show l i = 0 ∨ l i = 1 by omega) with hi | hi <;> norm_num [hi]
  simp only [hu,Finset.prod_const,Finset.card_univ,Fintype.card_fin,h.neg_one_pow] at hc
  norm_num at hc

theorem Neutral.odd (hx : Neutral x) (l : Fin n → Fin 2) (hn : Odd n) (hy : Good y) :
    ⟪x,state G Δ l y⟫_ℝ = 0 := by
  have he := (hx l).1 (not_balanced_odd l hn) y hy (by rw [one_smul]; exact hy)
  exact he.trans (zero_mul _)

theorem reference_read (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    {W : Family (Primary (magneticExtension K) Δ 3)}
    (hw : values W = tensor K Δ B) (c : Part)
    (l : Fin n → Fin 2) (hy : Good y) :
    ⟪component c W,state (magneticExtension K) Δ l y⟫_ℝ =
      Shear.single K Δ B (polarization c) l (0,inversion ∘ y) / size Δ y := by
  have hr := (represents_iff one_pos _).mp (reference_visible hν hS h hw c).unit (hy.word l)
  rw [vector_eq_state,reading,Gap.magneticProbe_target,one_smul,Real.one_rpow,one_mul] at hr
  exact hr

theorem reference_neutral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    {W : Family (Primary (magneticExtension K) Δ 3)}
    (hw : values W = tensor K Δ B) (c : Part) :
    Neutral (component c W) := by
  intro n l
  have hi (y : Config 2 n) (hy : Good y) :
      Function.Injective (Gap.withCenter (inversion ∘ y)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i,he⟩ => inv_ne (hy.2.1 i) he,
      inv_injective.comp hy.1⟩
  refine ⟨?_,?_,?_⟩
  · intro hl y hy _
    obtain ⟨j,hj⟩ := not_forall.mp hl
    let s := fun i => decide (i ≠ j)
    have he := single_color hν hS h (polarization c) B l (Equiv.refl _) s (hi y hy)
    have hs (i) : Color.coeff s (l i) = if l i = j then (-1:ℝ) else 1 := by
      by_cases h : l i = j <;> simp [s,Color.coeff,direction,h]
    simp only [hs,Equiv.coe_refl,Function.id_comp] at he
    rw [zero_mul,reference_read hν hS h hw c l hy]
    exact div_eq_zero_iff.mpr (Or.inl (by
      by_contra hn
      exact hj (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))))
  · intro e y hy _
    rw [one_smul,one_mul,reference_read hν hS h hw c l hy,
      reference_read hν hS h hw c _ hy]
    have he := single_color hν hS h (polarization c) B l e (fun _ => true) (hi y hy)
    have ht : (∏ i, Color.coeff (fun _ => true) (l i)) = 1 :=
      Finset.prod_eq_one fun i _ => by norm_num [Color.coeff,direction]
    rw [ht,one_mul] at he
    rw [he]
  · intro y hy _
    rw [neg_one_smul,one_mul,reference_read hν hS h hw c l hy,
      reference_read hν hS h hw c _ (good_neg hy)]
    have hs : size Δ (-y) = size Δ y := by simp [size,Geometry.radius_neg]
    have he : inversion ∘ (-y) = -(inversion ∘ y) := by
      funext i
      simp [inversion,Geometry.radius_neg]
    rw [hs,he,single_even hν hS h (polarization_symm c) B l (hi y hy)]

theorem residual_neutral (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T)
    (hW : Covariant (angles hc hb 3) W)
    (ht : Neutral (component c T)) (hw : Neutral (component c W)) (d : ℝ) :
    ∀ a b, Neutral ((residual T W d) a b).val := by
  refine neutral_entries hc hb (residual_covariant hT hW d) (c := c) ?_
  rw [residual_component]
  exact ht.sub hw d

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
