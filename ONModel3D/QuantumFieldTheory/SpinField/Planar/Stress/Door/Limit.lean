module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Cube
import Mathlib.Tactic.FieldSimp

/-! Two separated groups of deleted bonds in the thermodynamic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

open StatisticalMechanics.LayerBridge LayerBridge.Twist
open XY.Current (internalBonds mem_internal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Ω A B : Finset Site} {D E : Finset LatticeBond} {C : ℝ}

theorem tendsto_law (hν : IsFreeBoundaryState betaChi ν) :
    Tendsto (fun n => law (box n)) atTop (𝓝 ν) :=
  (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν

theorem tendsto_mass (hν : IsFreeBoundaryState betaChi ν) (D : Finset LatticeBond) :
    Tendsto (fun n => mass (law (box n)) D) atTop (𝓝 (mass ν D)) :=
  ((continuous_mass D).tendsto ν).comp (tendsto_law hν)

theorem eventually_internal (D : Finset LatticeBond) :
    ∀ᶠ n : ℕ in atTop, D ⊆ internalBonds (box n) := by
  filter_upwards [eventually_subset_box (D.image Prod.fst), eventually_subset_box (D.image target)]
    with n hs ht e he
  exact mem_internal.mpr ⟨hs (Finset.mem_image_of_mem _ he), ht (Finset.mem_image_of_mem _ he)⟩

theorem mass_lower (hν : IsFreeBoundaryState betaChi ν) (hd : Disjoint D E) :
    mass ν D * mass ν E ≤ mass ν (D ∪ E) := by
  refine le_of_tendsto_of_tendsto ((tendsto_mass hν D).mul (tendsto_mass hν E))
    (tendsto_mass hν _) ?_
  filter_upwards [eventually_internal D, eventually_internal E] with n hD hE
  let o : ↥(box n) := ⟨0, origin_mem _⟩
  rw [mass_eq o hD, mass_eq o hE, mass_eq o (Finset.union_subset hD hE),
    div_mul_div_comm, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (total_pos _ _)).mpr (total_lower o hd hD))
    (total_pos _ _).le

theorem mass_upper (hν : IsFreeBoundaryState betaChi ν)
    (ha : ∀ e ∈ D, e.1 ∈ A ∧ target e ∈ A) (hb : ∀ e ∈ E, e.1 ∈ B ∧ target e ∈ B)
    (hd : Disjoint A B) (hc : ∀ Ω, Angle.UniformCross Ω A B C) :
    mass ν (D ∪ E) ≤ Real.exp (2 * C) * mass ν D * mass ν E := by
  have he : Disjoint D E := Finset.disjoint_left.mpr fun e he he' =>
    Finset.disjoint_left.mp hd (ha e he).1 (hb e he').1
  refine le_of_tendsto_of_tendsto (tendsto_mass hν _)
    (((tendsto_mass hν D).const_mul _).mul (tendsto_mass hν E)) ?_
  filter_upwards [eventually_internal D, eventually_internal E] with n hD hE
  let o : ↥(box n) := ⟨0, origin_mem _⟩
  rw [mass_eq o hD, mass_eq o hE, mass_eq o (Finset.union_subset hD hE),
    ← mul_div_assoc (Real.exp _), div_mul_div_comm, ← div_div]
  apply div_le_div_of_nonneg_right _ (total_pos _ _).le
  exact (le_div_iff₀ (total_pos _ _)).mpr
    (total_upper o he hE (Finset.Subset.refl _) ha hb hd (hc _))

private theorem finite_upper (o : ↥Ω) (hD : D ⊆ internalBonds Ω)
    (ha : ∀ e ∈ D, e.1 ∈ A ∧ target e ∈ A) (hb : B ⊆ Ω) (hd : Disjoint A B)
    (hc : Angle.UniformCross Ω A B C)
    {F : Observable} (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hs : DependsOn F (B : Set Site)) :
    (∫ σ, F σ ∂(law Ω).toMeasure) * mass (law Ω) D ≤
      Real.exp (2 * C) * ∫ σ, F σ * tilt D σ ∂(law Ω).toMeasure := by
  let G := internalBonds Ω
  have hg : G ⊆ internalBonds Ω := Finset.Subset.refl _
  have he : G \ D ⊆ G := Finset.sdiff_subset
  have ha' (e) (hh : e ∈ G \ (G \ D)) : e.1 ∈ A ∧ target e ∈ A := by
    rw [Finset.sdiff_sdiff_eq_self hD] at hh
    exact ha _ hh
  have hs' := hs.mono (Finset.coe_subset.mpr hb)
  have H := average_compare o he hg ha' hd hc (continuous_sample hf)
    (fun _ => hp _) (sample_depends hb hs)
  rw [mass_eq o hD, integral_cut o hD hf hs', law,
    ← average_induced betaChi o (Finset.Subset.refl Ω) hf hs', ← Tube.weight_internal,
    ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (total_pos _ _).le
  refine (mul_le_mul_of_nonneg_right H (total_pos o (G \ D)).le).trans_eq ?_
  rw [mul_assoc]
  exact congrArg (_ * ·) (div_mul_cancel₀ _ (total_pos o (G \ D)).ne')

/-- An arbitrary nonnegative, distant local reading under the normalized cut. -/
theorem integral_upper (hν : IsFreeBoundaryState betaChi ν)
    (ha : ∀ e ∈ D, e.1 ∈ A ∧ target e ∈ A) (hd : Disjoint A B)
    (hc : ∀ Ω, Angle.UniformCross Ω A B C)
    {F : Observable} (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hs : DependsOn F (B : Set Site)) :
    (∫ σ, F σ ∂ν.toMeasure) ≤
      Real.exp (2 * C) * ∫ σ, F σ * factor ν D σ ∂ν.toMeasure := by
  simp only [factor, ← mul_div_assoc, integral_div]
  apply (le_div_iff₀ (mass_pos ν D)).mpr
  have hl {H : Observable} (hh : Continuous H) :
      Tendsto (fun n => ∫ σ, H σ ∂(law (box n)).toMeasure) atTop
        (𝓝 (∫ σ, H σ ∂ν.toMeasure)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap
      (⟨H, hh⟩ : C(SpinConfiguration 2, ℝ))).tendsto ν).comp (tendsto_law hν)
  refine le_of_tendsto_of_tendsto ((hl hf).mul (tendsto_mass hν D))
    ((hl (hf.fun_mul (continuous_tilt D))).const_mul _) ?_
  filter_upwards [eventually_internal D, eventually_subset_box B] with n hD hB
  exact finite_upper ⟨0, origin_mem n⟩ hD ha hB hd (hc _) hf hp hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door
end
