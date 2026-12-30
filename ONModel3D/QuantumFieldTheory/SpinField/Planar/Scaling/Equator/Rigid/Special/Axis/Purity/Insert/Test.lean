module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Products of continuous functions of single spins of the first plane are
total in the lattice plane. Such a product splits along any vertical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stress.Fixed (IsBoundedObservable Observable)
open Stress.Fixed.Construction (WallGate.approx)
open Recovery.Plane.Sheet.Mirror.Time (Bounded observe project_inner bounded_memLp readLp_ae
  project_test)
open Equator.Loop.Time.Light.Plane (Whole atom atom_ae atom_dense)
open Equator.Plane (Bit place digit measurable_digit)
open Equator.Plane.Bridge (Config Row hit hit_iff place_zero)
open scoped Topology ComplexInnerProductSpace ComplexConjugate

/-- A finite product of continuous functions of single spins in the plane. -/
structure Factors where
  index : Type
  finite : Fintype index
  site : index → Site
  plane : ∀ i, site i 0 = 0
  factor : index → Observable
  continuous : ∀ i, Continuous (factor i)
  depends : ∀ i, DependsOn (factor i) {site i}

namespace Factors

instance (F : Factors) : Fintype F.index := F.finite

open scoped Classical in
/-- The part of the product at the sites with the property p. -/
def on (F : Factors) (p : Site → Prop) (σ : Config) : ℝ :=
  ∏ i, if p (F.site i) then F.factor i σ else 1

def value (F : Factors) (σ : Config) : ℝ := ∏ i, F.factor i σ

variable (F : Factors) (p : Site → Prop)

theorem split (σ : Config) : F.value σ = F.on p σ * F.on (fun u => ¬ p u) σ := by
  classical
  rw [value,on,on,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : p (F.site i) <;> simp [h]

theorem on_continuous : Continuous (F.on p) := by
  classical
  refine continuous_finsetProd _ fun i _ => ?_
  by_cases h : p (F.site i)
  · simpa only [h,ite_true] using F.continuous i
  · simpa only [h,ite_false] using continuous_const

theorem on_depends : DependsOn (F.on p) {u | u 0 = 0 ∧ p u} := by
  classical
  intro σ τ he
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : p (F.site i)
  · simp only [h,ite_true]
    exact F.depends i fun u hu => he u (by rw [Set.mem_singleton_iff.mp hu]; exact ⟨F.plane i,h⟩)
  · simp only [h,ite_false]

/-- The finite set of sites of the product. -/
def support : Finset Site := Finset.univ.image F.site

theorem on_support : DependsOn (F.on p) (F.support : Set Site) := by
  classical
  intro σ τ he
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : p (F.site i)
  · simp only [h,ite_true]
    exact F.depends i fun u hu => he u (by
      rw [Set.mem_singleton_iff.mp hu]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · simp only [h,ite_false]

theorem support_plane {u : Site} (hu : u ∈ F.support) : u 0 = 0 := by
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hu
  exact F.plane i

theorem value_continuous : Continuous F.value := continuous_finsetProd _ fun i _ => F.continuous i

theorem complex_bounded {v : Observable} (hv : Continuous v) : Bounded fun σ => (v σ : ℂ) := by
  obtain ⟨C,hC⟩ := (IsBoundedObservable.of_continuous hv).2
  exact ⟨C,fun σ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hC σ⟩

/-- The vector of the plane given by the product. -/
def vector (ν : ProbabilityMeasure Config) : Whole ν :=
  observe ν (fun σ => (F.value σ : ℂ)) (Complex.measurable_ofReal.comp F.value_continuous.measurable)
    (complex_bounded F.value_continuous)

end Factors

/-- The products of continuous functions of single spins are total. -/
theorem factors_total {ν : ProbabilityMeasure Config} :
    (Submodule.span ℂ {v | ∃ F : Factors, F.vector ν = v}).topologicalClosure = ⊤ := by
  classical
  let K := (Submodule.span ℂ {v | ∃ F : Factors, F.vector ν = v}).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  change K = ⊤
  rw [← Submodule.orthogonal_eq_bot_iff]
  refine (Submodule.eq_bot_iff _).mpr fun y hy => ?_
  have hz (F : Factors) : ⟪F.vector ν,y⟫ = 0 := (K.mem_orthogonal y).mp hy _
    ((Submodule.span ℂ _).le_topologicalClosure (Submodule.subset_span ⟨F,rfl⟩))
  -- every cylinder vector is a weak limit of products
  have ha (t : Finset Bit) (r : Row t) : ⟪y,atom ν r⟫ = 0 := by
    let h (i : ↥t) : Observable := fun σ => if digit i.val.2 (σ (place i.val.1)) = r i then 1 else 0
    have hb (i : ↥t) : IsBoundedObservable (h i) := by
      refine ⟨Measurable.ite ?_ measurable_const measurable_const,1,fun σ => ?_⟩
      · exact measurableSet_eq_fun ((measurable_digit i.val.2).comp (measurable_pi_apply _))
          measurable_const
      · by_cases hh : digit i.val.2 (σ (place i.val.1)) = r i <;> simp [h,hh]
    have hd (i : ↥t) : DependsOn (h i) {place i.val.1} := fun σ τ he => by
      simp only [h,he _ (Set.mem_singleton _)]
    choose R g hg hgd hR hlim _ using fun i => WallGate.approx ν ν (hb i) (hd i)
    let F (k : ℕ) : Factors :=
      { index := ↥t
        finite := inferInstance
        site := fun i => place i.val.1
        plane := fun i => place_zero i.val.1
        factor := fun i => g i k
        continuous := fun i => hg i k
        depends := fun i => hgd i k }
    have hprod (σ : Config) : (∏ i, h i σ) = (hit r).indicator (fun _ => (1:ℝ)) σ := by
      by_cases hσ : σ ∈ hit r
      · rw [Set.indicator_of_mem hσ]
        exact Finset.prod_eq_one fun i _ => ite_eq_left (hit_iff.mp hσ i)
      · rw [Set.indicator_of_notMem hσ]
        obtain ⟨i,hi⟩ := not_forall.mp (mt hit_iff.mpr hσ)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    have hl : Tendsto (fun k => ⟪y,(F k).vector ν⟫) atTop (𝓝 ⟪y,atom ν r⟫) := by
      have h₁ (k : ℕ) : ⟪y,(F k).vector ν⟫ =
          ∫ σ, conj (y.val σ) * ((∏ i, g i k σ : ℝ) : ℂ) ∂ν.toMeasure := by
        refine (project_inner ν _ _).trans ?_
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        have hm : Measurable fun σ => ((F k).value σ : ℂ) :=
          Complex.measurable_ofReal.comp (F k).value_continuous.measurable
        filter_upwards [(bounded_memLp ν hm (Factors.complex_bounded (F k).value_continuous)).coeFn_toLp]
          with σ hσ
        rw [hσ,RCLike.inner_apply']
        rfl
      have h₂ : ⟪y,atom ν r⟫ = ∫ σ, conj (y.val σ) * ((∏ i, h i σ : ℝ) : ℂ) ∂ν.toMeasure := by
        change ⟪y.val,(atom ν r).val⟫ = _
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [atom_ae ν r] with σ hσ
        rw [hσ,RCLike.inner_apply',hprod σ]
        by_cases hh : σ ∈ hit r <;> simp [hh]
      simp only [h₁,h₂]
      have hR₀ (i : ↥t) : 0 ≤ R i := (abs_nonneg _).trans (hR i 0 (Stress.Fixed.exterior 0))
      refine tendsto_integral_of_dominated_convergence (fun σ => ‖y.val σ‖ * ∏ i, R i) (fun k => ?_)
        (((Lp.memLp y.val).integrable one_le_two).norm.mul_const _) (fun k => .of_forall fun σ => ?_) ?_
      · exact (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable y.val)).mul
          (Complex.measurable_ofReal.comp (F k).value_continuous.measurable).aestronglyMeasurable
      · rw [norm_mul,RCLike.norm_conj,Complex.norm_real,norm_prod]
        gcongr with i
        exact hR i k σ
      · filter_upwards [ae_all_iff.mpr hlim] with σ hσ
        exact ((Complex.continuous_ofReal.tendsto _).comp
          (tendsto_finsetProd _ fun i _ => hσ i)).const_mul _
    have h₀ (k : ℕ) : ⟪y,(F k).vector ν⟫ = 0 := (inner_conj_symm (𝕜 := ℂ) y ((F k).vector ν)).symm.trans
      (by rw [hz,map_zero])
    simp only [h₀] at hl
    exact (tendsto_nhds_unique hl tendsto_const_nhds)
  have hs : Submodule.span ℂ {v | ∃ (t : Finset Bit) (r : Row t), atom ν r = v} ≤ (ℂ ∙ y)ᗮ :=
    Submodule.span_le.mpr (by
      rintro _ ⟨t,r,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ha t r))
  have ht := Submodule.topologicalClosure_minimal _ hs (Submodule.isClosed_orthogonal _)
  rw [atom_dense ν] at ht
  exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (ht (Submodule.mem_top (x := y))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
