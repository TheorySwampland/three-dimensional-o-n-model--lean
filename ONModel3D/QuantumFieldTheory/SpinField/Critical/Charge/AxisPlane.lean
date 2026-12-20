module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Collapse
public import Mathlib.Analysis.Normed.Module.Normalize

/-! Coordinate projections of the nested intersection are collinear.
Vanishing of the corresponding two-row minors gives a unit direction
for a line containing the full intersection, including the singleton case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open Set
open scoped Topology InnerProductSpace

variable {ι : Type} [Fintype ι]

abbrev AxisPair (ι : Type) := {p : ι × ι // p.1 ≠ p.2}

variable [DecidableEq ι]

def axisPlane (p : AxisPair ι) : Plane (EuclideanSpace ℝ ι) where
  normals := Metric.sphere 0 1 ∩
    (Submodule.span ℝ {EuclideanSpace.single p.val.1 (1 : ℝ),
      EuclideanSpace.single p.val.2 1} : Set (EuclideanSpace ℝ ι))
  compact := (isCompact_sphere _ _).inter_right (Submodule.isClosed_of_finiteDimensional _)
  frame := by
    refine ⟨EuclideanSpace.single p.val.1 1,EuclideanSpace.single p.val.2 1,
      ?_,?_,?_,fun s t h => ⟨?_,Submodule.mem_span_pair.mpr ⟨s,t,rfl⟩⟩⟩
    · simp [EuclideanSpace.single,PiLp.norm_single]
    · simp [EuclideanSpace.single,PiLp.norm_single]
    · rw [EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single,p.property]
    · simpa [Metric.mem_sphere] using h

def Flat (C : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∀ p : AxisPair ι, ∃ v ∈ (axisPlane p).normals,
    ∀ x ∈ C, ∀ y ∈ C, ⟪v,x⟫_ℝ = ⟪v,y⟫_ℝ

variable {C : Set (EuclideanSpace ℝ ι)} {x y z : EuclideanSpace ℝ ι}

theorem Flat.minor (h : Flat C) (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (i j : ι) :
    (y i - x i) * (z j - x j) = (y j - x j) * (z i - x i) := by
  by_cases hij : i = j
  · subst j
    rfl
  obtain ⟨v,⟨hv,hs⟩,he⟩ := h ⟨(i,j),hij⟩
  change v ∈ Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ),
    EuclideanSpace.single j 1} at hs
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hs
  have hy' := he y hy x hx
  have hz' := he z hz x hx
  simp only [inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left,
    starRingEnd_apply,star_trivial,one_mul] at hy' hz'
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      simp [ha,hb] at hv
    apply mul_left_cancel₀ hb
    linear_combination (y i - x i) * hz' - (z i - x i) * hy'
  · apply mul_left_cancel₀ ha
    linear_combination (z j - x j) * hy' - (y j - x j) * hz'

theorem Flat.direction [Nontrivial (EuclideanSpace ℝ ι)] (h : Flat C) (hx : x ∈ C) :
    ∃ q : EuclideanSpace ℝ ι, ‖q‖ = 1 ∧ ∀ z ∈ C, ∃ t : ℝ, z - x = t • q := by
  by_cases h' : ∀ y ∈ C, y = x
  · obtain ⟨v,hv⟩ := exists_ne (0 : EuclideanSpace ℝ ι)
    exact ⟨NormedSpace.normalize v,NormedSpace.norm_normalize hv,
      fun z hz => ⟨0,by rw [h' z hz,sub_self,zero_smul]⟩⟩
  push Not at h'
  obtain ⟨y,hy,hyx⟩ := h'
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by
    by_contra! he
    exact hyx (by ext i; exact he i)
  refine ⟨NormedSpace.normalize (y - x), NormedSpace.norm_normalize (sub_ne_zero.mpr hyx),?_⟩
  intro z hz
  refine ⟨(z i - x i) / (y i - x i) * ‖y - x‖,?_⟩
  rw [mul_smul,NormedSpace.norm_smul_normalize]
  ext j
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  apply (eq_div_iff (sub_ne_zero.mpr hi)).mpr
  rw [mul_comm,h.minor hx hy hz i j,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
