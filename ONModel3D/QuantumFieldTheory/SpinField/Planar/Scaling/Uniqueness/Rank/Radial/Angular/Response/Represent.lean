module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Ideal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Tested

/-! Uniform approximation on a compact set by tested readings, with
the approximants kept inside the indicated support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter MeasureTheory
open scoped Topology
namespace Response

variable {X : Type} [MeasurableSpace X] {ι : Type*} {l : Filter ι}
    {μ : Measure X} {F : ι → X → ℝ} {f w : X → ℝ}

variable [TopologicalSpace X]

def represented (K S : Set X) (l : Filter ι) (μ : Measure X)
    (F : ι → X → ℝ) (f : X → ℝ) : Submodule ℝ C(↥K,ℝ) where
  carrier := {g | ∃ v, Tested l μ F f v ∧ (∀ x, x ∉ S → v x = 0) ∧ ∀ x : ↥K, v x = g x}
  zero_mem' := ⟨0,Tested.zero,fun _ _ => rfl,fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨u,hu,hu',h⟩ ⟨v,hv,hv',h'⟩
    exact ⟨u+v,hu.add hv,fun x hx => by rw [Pi.add_apply,hu' x hx,hv' x hx,zero_add],
      fun x => congrArg₂ (·+·) (h x) (h' x)⟩
  smul_mem' := by
    rintro c a ⟨u,hu,hu',h⟩
    exact ⟨c • u,hu.smul c,fun x hx => by rw [Pi.smul_apply,hu' x hx,smul_zero],
      fun x => congrArg (c • ·) (h x)⟩

theorem represent {K S : Set X} (hK : IsCompact K) [T2Space X]
    {T G : Set C(↥K,ℝ)}
    (hT : (Algebra.adjoin ℝ T).SeparatesPoints)
    (hG : ∀ r ∈ T, ∀ g ∈ G, r*g ∈ G)
    (ht : G ⊆ represented K S l μ F f)
    (hw : Continuous w)
    (hh : ∀ x : ↥K, w x ≠ 0 → ∃ g ∈ G, g x ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ v, Tested l μ F f v ∧ (∀ x, x ∉ S → v x = 0) ∧ ∀ x ∈ K, |w x - v x| < ε := by
  let _ := isCompact_iff_compactSpace.mp hK
  let u : C(↥K,ℝ) := ⟨fun x => w x,hw.comp continuous_subtypeVal⟩
  have hs := supported_closure hT hG u hh
  obtain ⟨g,hg,hu⟩ := Metric.mem_closure_iff.mp hs _ he
  obtain ⟨v,hv,hv',ha⟩ := Submodule.span_le.mpr ht hg
  refine ⟨v,hv,hv',fun x hx => ?_⟩
  have hb := (ContinuousMap.dist_apply_le_dist (f := u) (g := g) ⟨x,hx⟩).trans_lt hu
  rw [Real.dist_eq,← ha] at hb
  exact hb

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
