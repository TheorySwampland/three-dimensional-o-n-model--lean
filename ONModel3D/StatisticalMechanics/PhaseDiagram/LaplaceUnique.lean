module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! A compactly supported law is determined by its Laplace transform on
any positive box of parameters. The finite index set may be empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Laplace

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype I] {β : ℝ}

def exponent (F : I → C(X,ℝ)) : (I → ℝ) →L[ℝ] C(X,ℝ) :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).smulRight (F i)

theorem exponent_apply (F : I → C(X,ℝ)) (d : I → ℝ) :
    exponent F d = ∑ i, d i • F i := by
  simp [exponent]

def test (F : I → C(X,ℝ)) (d : I → ℝ) : C(X,ℝ) := NormedSpace.exp (exponent F d)

theorem test_apply (F : I → C(X,ℝ)) (d : I → ℝ) (x : X) :
    test F d x = Real.exp (∑ i, d i * F i x) := by
  simp only [test,exp_apply,exponent_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul]

theorem test_zero (F : I → C(X,ℝ)) : test F 0 = 1 := by
  ext x
  simp [test_apply]

theorem test_add (F : I → C(X,ℝ)) (d e : I → ℝ) :
    test F (d+e) = test F d * test F e := by
  unfold test
  rw [map_add,NormedSpace.exp_add]

variable {F : I → C(X,ℝ)} {L : C(X,ℝ) →L[ℝ] ℝ}

theorem extend (hβ : 0 < β)
    (h : ∀ d : I → ℝ, (∀ i, d i ∈ Set.Icc 0 β) → L (test F d) = 0) :
    ∀ d, L (test F d) = 0 := by
  have ha : AnalyticOnNhd ℝ (fun d => L (test F d)) Set.univ := by
    intro d _
    exact (L.analyticAt _).comp
      ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp ((exponent F).analyticAt d))
  have hz : AnalyticOnNhd ℝ (fun _ : I → ℝ => (0:ℝ)) Set.univ :=
    fun _ _ => analyticAt_const
  let d₀ : I → ℝ := fun _ => β/2
  have hb : ∀ᶠ d in 𝓝 d₀, ∀ i, d i ∈ Set.Icc 0 β := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).tendsto d₀).eventually
      (mem_of_superset (Ioo_mem_nhds (half_pos hβ) (half_lt_self hβ)) Set.Ioo_subset_Icc_self)
  have he := ha.eq_of_eventuallyEq hz (hb.mono h)
  exact congrFun he

private theorem vanish_adjoin (h : ∀ d, L (test F d) = 0) {f : C(X,ℝ)}
    (hf : f ∈ Algebra.adjoin ℝ (Set.range (test F))) : L f = 0 := by
  let Z := fun g : C(X,ℝ) => ∀ d, L (g * test F d) = 0
  have hm : ∀ g, Z g → Z (f * g) := by
    refine Algebra.adjoin_induction (p := fun a _ => ∀ g, Z g → Z (a * g)) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨e,rfl⟩ g hg d
      rw [mul_comm (test F e) g,mul_assoc,← test_add,hg]
    · intro r g hg d
      rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,smul_mul_assoc,map_smul,
        hg,smul_zero]
    · intro a b _ _ ha hb g hg d
      rw [add_mul,add_mul,map_add,ha g hg,hb g hg,zero_add]
    · intro a b _ _ ha hb g hg
      rw [mul_assoc]
      exact ha _ (hb _ hg)
  have h1 : Z 1 := fun d => by rw [one_mul,h]
  simpa only [test_zero,mul_one] using hm 1 h1 0

theorem eq_zero (hβ : 0 < β)
    (hs : ∀ x y : X, x ≠ y → ∃ i, F i x ≠ F i y)
    (h : ∀ d : I → ℝ, (∀ i, d i ∈ Set.Icc 0 β) → L (test F d) = 0) : L = 0 := by
  classical
  let A := Algebra.adjoin ℝ (Set.range (test F))
  have ha : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := hs x y hxy
    let d : I → ℝ := Pi.single i 1
    refine ⟨test F d,⟨_,Algebra.subset_adjoin (Set.mem_range_self d),rfl⟩,?_⟩
    simpa [d,test_apply,Pi.single_apply] using hi
  have hz : closure (A : Set C(X,ℝ)) ⊆ {f | L f = 0} :=
    closure_minimal (fun _ hf => vanish_adjoin (extend hβ h) hf)
      (isClosed_eq L.continuous continuous_const)
  apply ContinuousLinearMap.ext
  intro f
  exact hz (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A ha f)

end Laplace


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
