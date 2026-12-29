module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Normed.Operator.Extend

/-! A bound on finite magnetic readings supplies a unique representing
vector in the closed span of the probes, with the same norm bound. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Set
open scoped InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} {f : ι → ℂ} {C : ℝ}

/-- The readings are bounded on finite linear combinations of the probes. -/
def Bounded (v : ι → E) (f : ι → ℂ) (C : ℝ) : Prop :=
  ∀ c : ι →₀ ℂ, ‖Finsupp.linearCombination ℂ f c‖ ≤ C * ‖Finsupp.linearCombination ℂ v c‖

theorem Bounded.ext {x y : E} (hx : x ∈ (Submodule.span ℂ (range v)).topologicalClosure)
    (hy : y ∈ (Submodule.span ℂ (range v)).topologicalClosure)
    (he : ∀ i, ⟪x,v i⟫_ℂ = ⟪y,v i⟫_ℂ) : x = y := by
  let T := InnerProductSpace.toDualMap ℂ E (x-y)
  have hspan : Submodule.span ℂ (range v) ≤ T.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change ⟪x-y,v i⟫_ℂ = 0
    rw [inner_sub_left, he i, sub_self]
  have hcl := (Submodule.span ℂ (range v)).topologicalClosure_minimal hspan T.isClosed_ker
  have hz := hcl ((Submodule.span ℂ (range v)).topologicalClosure.sub_mem hx hy)
  change ⟪x-y,x-y⟫_ℂ = 0 at hz
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

variable [CompleteSpace E]

theorem Bounded.exists (h : Bounded v f C) (hc : 0 ≤ C) :
    ∃ x : E, x ∈ (Submodule.span ℂ (range v)).topologicalClosure ∧ ‖x‖ ≤ C ∧
      ∀ i, ⟪x,v i⟫_ℂ = f i := by
  rw [← Finsupp.range_linearCombination ℂ (v := v)]
  let g := Finsupp.linearCombination ℂ v
  let F := Finsupp.linearCombination ℂ f
  let W := (LinearMap.range g).topologicalClosure
  let : CompleteSpace W := (LinearMap.range g).isClosed_topologicalClosure.completeSpace_coe
  let J := g.codRestrict W fun c => (LinearMap.range g).le_topologicalClosure
    (LinearMap.mem_range_self g c)
  have hd : DenseRange J := by
    intro x
    apply closure_subtype.mpr
    rw [← Set.range_comp]
    exact x.property
  have hnorm (c : ι →₀ ℂ) : ‖F c‖ ≤ C * ‖J c‖ := h c
  let φ := F.extendOfNorm J
  let e := InnerProductSpace.toDual ℂ W
  let y := e.symm φ
  refine ⟨y.val,y.property,?_,fun i => ?_⟩
  · change ‖y‖ ≤ C
    rw [show ‖y‖ = ‖φ‖ from e.symm.norm_map φ]
    exact LinearMap.opNorm_extendOfNorm_le hd hc hnorm
  · let c : ι →₀ ℂ := Finsupp.single i 1
    have hv : (J c).val = v i := by
      change g c = v i
      simp only [g, c, Finsupp.linearCombination_single, one_smul]
    calc
      ⟪y.val,v i⟫_ℂ = ⟪y,J c⟫_ℂ := by
        change ⟪y.val,v i⟫_ℂ = ⟪y.val,(J c).val⟫_ℂ
        rw [hv]
      _ = φ (J c) := InnerProductSpace.toDual_symm_apply
      _ = F c := LinearMap.extendOfNorm_eq hd ⟨C,hnorm⟩ c
      _ = f i := by simp only [F, c, Finsupp.linearCombination_single, one_smul]

theorem Bounded.le (h : Bounded v f C) (hc : 0 ≤ C) {x : E}
    (hx : x ∈ (Submodule.span ℂ (range v)).topologicalClosure)
    (he : ∀ i, ⟪x,v i⟫_ℂ = f i) : ‖x‖ ≤ C := by
  obtain ⟨y,hy,hn,hf⟩ := h.exists hc
  rw [Bounded.ext hx hy fun i => (he i).trans (hf i).symm]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
