module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Projection.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Generator
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Simultaneous lifts of a family of scalar observables. Bounding
all coefficients makes the set of representatives compact in the
product topology. The force ideal is tested by finite linear readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open MvPowerSeries Module Selection.Projection
open UniqueCFT.Rigidity.Arc (Jet)

variable {ι : Type} [Fintype ι] {E : Type*} [TopologicalSpace E] {p : E → Formal ι}

private theorem jet_continuous (h : ∀ d, Continuous fun x => coeff d (p x))
    {n : ℕ} (φ : Formal ι →ₐ[ℂ] Jet ℂ n) (hφ : IsLocalHom φ)
    (L : Dual ℂ (Jet ℂ n)) : Continuous fun x => L (φ (p x)) := by
  have he (x : E) : L (φ (p x)) =
      ∑ d ∈ Jet.box ι n, (L.comp (φ.toLinearMap.comp (monomial d))) (coeff d (p x)) := by
    conv_lhs => rw [← read_cut le_rfl (p x) φ hφ,cut,map_sum,map_sum]
    rfl
  simp_rw [he]
  exact continuous_finsetSum _ fun d _ =>
    (L.comp (φ.toLinearMap.comp (monomial d))).continuous_of_finiteDimensional.comp (h d)

theorem closed (F : ι → Formal ι) (h : ∀ d, Continuous fun x => coeff d (p x)) :
    IsClosed {x | p x ∈ forceIdeal F} := by
  have he (x) : p x ∈ forceIdeal F ↔
      ∀ n, ∀ φ : Formal ι →ₐ[ℂ] Jet ℂ n, IsLocalHom φ →
        (∀ i, φ (F i) = 0) → ∀ L : Dual ℂ (Jet ℂ n), L (φ (p x)) = 0 := by
    simp only [forceIdeal,Ideal.mem_iInf,RingHom.mem_ker,Module.forall_dual_apply_eq_zero_iff]
  simp_rw [he,Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun φ => isClosed_iInter fun hφ =>
    isClosed_iInter fun _ => isClosed_iInter fun L =>
      isClosed_eq (jet_continuous h φ hφ L) continuous_const

def Admits (F : ι → Formal ι) (B : (ι →₀ ℕ) → ℝ) (g : Formal ι) : Prop :=
  ∃ q : Formal ι, g - q ∈ forceIdeal F ∧ ∀ d, ‖coeff d q‖ ≤ B d

theorem closed_admits (F : ι → Formal ι) (h : ∀ d, Continuous fun x => coeff d (p x))
    (B : (ι →₀ ℕ) → ℝ) :
    IsClosed {x | Admits F B (p x)} := by
  let S := {a : (ι →₀ ℕ) → ℂ | ∀ d, a d ∈ Metric.closedBall 0 (B d)}
  have hS : IsCompact S := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  let f (a : S) : Formal ι := a.val
  let U := {v : E × S | p v.1 - f v.2 ∈ forceIdeal F}
  have hu : IsClosed U := by
    apply closed
    intro d
    simp only [map_sub]
    exact ((h d).comp continuous_fst).sub
      ((continuous_apply d).comp (continuous_subtypeVal.comp continuous_snd))
  have he : {x | Admits F B (p x)} = Prod.fst '' U := by
    ext x
    constructor
    · rintro ⟨q,hq,hb⟩
      have hm : (fun d => coeff d q) ∈ S := fun d => by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact hb d
      exact ⟨(x,⟨_,hm⟩),hq,rfl⟩
    rintro ⟨⟨x,a⟩,ha,rfl⟩
    refine ⟨f a,ha,fun d => ?_⟩
    have hb := a.property d
    rwa [Metric.mem_closedBall,dist_zero_right] at hb
  rw [he]
  let := isCompact_iff_compactSpace.mp hS
  exact isClosedMap_fst_of_compactSpace _ hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end
