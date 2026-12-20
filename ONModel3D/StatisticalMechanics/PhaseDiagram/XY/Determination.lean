module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Moment
public import ONModel3D.StatisticalMechanics.Recovery
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Finite character moments determine the entire spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {S : Finset Site} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem chargeTest_one (S : Finset Site) : chargeTest (1 : Charge ↥S) 1 = 1 := by
  ext η
  change re (1 * 1) = 1
  simp [re]

theorem chargeTest_mul (p q : Charge ↥S) (z v : Circle) :
    chargeTest p z * chargeTest q v =
      (1/2 : ℝ) • (chargeTest (p*q) (z*v) + chargeTest (p/q) (z/v)) := by
  ext η
  let a := p (points ↥S η)
  let b := q (points ↥S η)
  change re (a*z) * re (b*v) = 1/2 * (re (a*b*(z*v)) + re (a/b*(z/v)))
  rw [show a*b*(z*v) = (a*z)*(b*v) by ac_rfl, ← mul_div_mul_comm,
    real_div,real_mul (a*z) (b*v)]
  ring

theorem chargeTest_separates (x y : Pattern 2 S) (h : x ≠ y) :
    ∃ (p : Charge ↥S) (z : Circle), chargeTest p z x ≠ chargeTest p z y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨z,hz⟩ := exists_align ((point (x i) : ℂ) - (point (y i) : ℂ))
  refine ⟨evaluation i,z,fun he => hi (point.injective (Subtype.ext ?_))⟩
  change ((point (x i) : ℂ) * (z:ℂ)).re = ((point (y i) : ℂ) * (z:ℂ)).re at he
  have hr := congrArg Complex.re hz
  rw [sub_mul,Complex.sub_re,he,sub_self,Complex.ofReal_re] at hr
  exact sub_eq_zero.mp (norm_eq_zero.mp hr.symm)

private theorem vanish_adjoin {L : C(Pattern 2 S,ℝ) →L[ℝ] ℝ}
    (h : ∀ p z, L (chargeTest p z) = 0)
    {f : C(Pattern 2 S,ℝ)}
    (hf : f ∈ Algebra.adjoin ℝ {F | ∃ p z, F = chargeTest p z}) : L f = 0 := by
  let Z := fun g : C(Pattern 2 S,ℝ) => ∀ p z, L (g * chargeTest p z) = 0
  have hm : ∀ g, Z g → Z (f * g) := by
    refine Algebra.adjoin_induction (p := fun a _ => ∀ g, Z g → Z (a * g)) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨p,z,rfl⟩ g hg q v
      rw [mul_comm (chargeTest p z) g,mul_assoc,chargeTest_mul,mul_smul_comm,mul_add,
        map_smul,map_add,hg,hg,add_zero,smul_zero]
    · intro r g hg p z
      rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,smul_mul_assoc,map_smul,
        hg,smul_zero]
    · intro a b _ _ ha hb g hg p z
      rw [add_mul,add_mul,map_add,ha g hg,hb g hg,zero_add]
    · intro a b _ _ ha hb g hg
      rw [mul_assoc]
      exact ha _ (hb _ hg)
  have h1 : Z 1 := fun p z => by rw [one_mul,h]
  simpa only [chargeTest_one,mul_one] using hm 1 h1 1 1

theorem eq_zero_of_charge {L : C(Pattern 2 S,ℝ) →L[ℝ] ℝ}
    (h : ∀ p z, L (chargeTest p z) = 0) : L = 0 := by
  let A := Algebra.adjoin ℝ {F : C(Pattern 2 S,ℝ) | ∃ p z, F = chargeTest p z}
  have ha : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨p,z,hz⟩ := chargeTest_separates x y hxy
    have hmem : chargeTest p z ∈ A := Algebra.subset_adjoin ⟨p,z,rfl⟩
    exact ⟨_,⟨_,hmem,rfl⟩,hz⟩
  have hz : closure (A : Set C(Pattern 2 S,ℝ)) ⊆ {f | L f = 0} :=
    closure_minimal (fun _ hf => vanish_adjoin h hf) (isClosed_eq L.continuous continuous_const)
  apply ContinuousLinearMap.ext
  intro f
  exact hz (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A ha f)

theorem ext_of_moment (h : ∀ S : Finset Site, ∀ p : Charge ↥S, moment μ p = moment ν p) :
    μ = ν := by
  apply ext_of_observe
  intro S F
  let r : C(SpinConfiguration 2,Pattern 2 S) := ⟨_,continuous_pi fun i => continuous_apply i.val⟩
  let L := (testIntegral μ.toMeasure - testIntegral ν.toMeasure).comp
    (ContinuousMap.compCLM ℝ ℝ r)
  have hL : L = 0 := by
    apply eq_zero_of_charge
    intro p z
    change readings μ (observe (chargeTest p z)) - readings ν (observe (chargeTest p z)) = 0
    rw [readings_charge,readings_charge,h,sub_self]
  exact sub_eq_zero.mp (show L F = 0 by rw [hL]; rfl)

theorem DominatesCharges.ext (hd : DominatesCharges β ν) (hβ : 0 ≤ β)
    (hg : IsGibbsState β ν) (hμ : IsGibbsState β μ)
    (he : ∀ S : Finset Site, ∀ p : Charge ↥S,
      readings μ (observe (chargeTest p 1)) = readings ν (observe (chargeTest p 1))) : μ = ν :=
  ext_of_moment fun S p => hd.moment_eq hβ hg hμ p (he S p)

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
