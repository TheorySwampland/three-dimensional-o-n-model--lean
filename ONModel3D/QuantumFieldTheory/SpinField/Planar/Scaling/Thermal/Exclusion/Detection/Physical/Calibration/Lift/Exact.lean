module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift.Diagonal

/-! A single contraction in the moving angular patch implements the
operator and its adjoint on every vector of a separable physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift

open Filter
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Recover
open scoped InnerProductSpace Topology
attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Ultrafilter Index} {P : Patch} {J : H →ₗᵢ[ℂ] Space V Wave.Layer}
    {M : VonNeumannAlgebra H} {A B : H →L[ℂ] H} {s : Finset H} {C D : ℝ}

open TopologicalSpace (denseSeq denseRange_denseSeq SeparableSpace)

variable [Nontrivial H] [SeparableSpace H] {U : Ultrafilter ℕ}

theorem contractive (hV : (V : Filter Index) ≤ mesh U)
    (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p) (hl : Localized V J P M)
    (hA : A ∈ M) (ha : ‖A‖ ≤ 1) :
    ∃ X : operators Wave.Layer, Wave.On V P X ∧ (∀ p, ‖X.val p‖ ≤ 1) ∧
      (∀ x, operator V X (J x) = J (A x)) ∧
      ∀ x, operator V (dagger X) (J x) = J (star A x) := by
  classical
  let f := denseSeq H
  have hd := digits_atTop hV
  choose x hx using fun k => vector_surjective V hd (J (f k))
  choose y hy using fun k => vector_surjective V hd (J (A (f k)))
  choose z hz using fun k => vector_surjective V hd (J (star A (f k)))
  have h (n : ℕ) : ∃ X : operators Wave.Layer, Wave.On V P X ∧ (∀ i, ‖X.val i‖ ≤ 1) ∧
      ∀ k < n, ‖operator V X (vector V (x k)) - vector V (y k)‖ ≤ error n * ‖vector V (x k)‖ ∧
        ‖star (operator V X) (vector V (x k)) - vector V (z k)‖ ≤ error n * ‖vector V (x k)‖ := by
    obtain ⟨B,⟨X,hX,hb,he⟩,hB⟩ :=
      approximate hV hP hl hA ha ((Finset.range n).image f) (error_pos n)
    refine ⟨X,hX,hb,fun k hk => ?_⟩
    obtain ⟨h₁,h₂⟩ := he _ (Finset.mem_image_of_mem f (Finset.mem_range.mpr hk))
    rw [hx,hy,hz,h₁,h₂,← map_sub,← map_sub,
      J.norm_map,J.norm_map,J.norm_map]
    exact ⟨(B-A).le_of_opNorm_le hB _,(star B-star A).le_of_opNorm_le
      (by rw [← star_sub,norm_star]; exact hB) _⟩
  obtain ⟨X,hX,hb,he⟩ := diagonal hd x y z h
  have hs : operator V (dagger X) = star (operator V X) :=
    operator_adjoint V (.of_forall fun _ => rfl)
  have he' (k : ℕ) : operator V X (J (f k)) = J (A (f k)) ∧
      operator V (dagger X) (J (f k)) = J (star A (f k)) := by
    rw [hs,← hx,← hy,← hz]
    exact he k
  refine ⟨X,hX,hb,fun a => ?_,fun a => ?_⟩
  · exact (denseRange_denseSeq H).induction_on (p := fun v => operator V X (J v) = J (A v))
      a (isClosed_eq (by fun_prop) (by fun_prop)) fun k => (he' k).1
  exact (denseRange_denseSeq H).induction_on
    (p := fun v => operator V (dagger X) (J v) = J (star A v)) a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun k => (he' k).2

theorem bounded (hV : (V : Filter Index) ≤ mesh U)
    (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p) (hl : Localized V J P M)
    (hA : A ∈ M) : ∃ X : operators Wave.Layer, Wave.On V P X ∧
      ∀ x, operator V X (J x) = J (A x) := by
  let r : ℝ := ‖A‖ + 1
  have hr : 0 < r := by unfold r; positivity
  have ha : ‖(r:ℂ)⁻¹ • A‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr,mul_one]
    exact (le_add_of_nonneg_right zero_le_one)
  obtain ⟨X,hX,_,he,_⟩ := contractive hV hP hl (M.toStarSubalgebra.smul_mem hA _) ha
  refine ⟨(r:ℂ) • X,on_smul hX _,fun x => ?_⟩
  rw [operator_smul,_root_.smul_apply,he,_root_.smul_apply,map_smul,
    smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift
end
