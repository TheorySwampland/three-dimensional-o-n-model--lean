module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Moment
public import Mathlib.Topology.Order.IsLUB

/-! The diagonal fourth-order test and extraction on strictly decreasing meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian

open Critical Filter MeasureTheory QFTInfra.WightmanAxiom
open scoped Topology

/-- A test on the first spin coordinate only. This does not assert a
joint Gaussian law or exclude a contact contribution to the two-point function. -/
def DiagonalWick (μ : FieldLaw 2) : Prop :=
  ∀ f : RealTest, (∀ x, 0 ≤ f x) →
    fourthCumulant μ (EuclideanSpace.single (0 : Fin 2) 1) (fun _ => f) = 0

/-- Vanishing of the diagonal cumulant at all sufficiently fine scales,
in the sense of a limit for each fixed nonnegative test. -/
def VanishingFourth (ν : ProbabilityMeasure (SpinConfiguration 2))
    (F : Spacing → SpinConfiguration 2 → Field 2) : Prop :=
  ∀ f : RealTest, (∀ x, 0 ≤ f x) →
    Tendsto (fun b => fourthCumulant (ν.map (F b))
      (EuclideanSpace.single (0 : Fin 2) 1) (fun _ => f)) atBot (𝓝 0)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing} {μ : FieldLaw 2}

theorem VanishingFourth.diagonal (h : VanishingFourth ν F) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) : DiagonalWick μ := by
  intro f hf
  exact tendsto_nhds_unique (Ratio.tendsto_fourthCumulant hl _ _)
    ((h f hf).comp (Ratio.tendsto_atBot_of_vanishing ha))

/-- Select actual positive lattice spacings witnessing a frequent event.
The sequence decreases strictly even if the event holds only on a thin set. -/
theorem strict_mesh_of_frequently {P : Spacing → Prop}
    (hp : ∃ᶠ b in atBot, P b) :
    ∃ a : ℕ → Spacing, StrictAnti a ∧ Vanishing a ∧ ∀ j, P (a j) := by
  let s : Set ℝ := {x | ∃ h : 0 < x, P ⟨x,h⟩}
  have hglb : IsGLB s 0 := by
    refine ⟨fun x hx => hx.choose.le, fun r hr => ?_⟩
    by_contra! h
    obtain ⟨b,hb,hbr⟩ := (hp.and_eventually
      (eventually_le_atBot (⟨r/2,half_pos h⟩ : Spacing))).exists
    have h₁ := hr (show b.val ∈ s from ⟨b.property,hb⟩)
    exact (not_lt_of_ge h₁) (lt_of_le_of_lt (show b.val ≤ r / 2 from hbr) (half_lt_self h))
  obtain ⟨b,hb⟩ := hp.exists
  have hn : s.Nonempty := ⟨b.val,b.property,hb⟩
  obtain ⟨u,hu,hu₀,ht,hs⟩ := hglb.exists_seq_strictAnti_tendsto_of_notMem
    (fun h => (lt_irrefl (0 : ℝ)) h.choose) hn
  exact ⟨fun j => ⟨u j,hu₀ j⟩,fun _ _ h => hu h,ht,fun j => (hs j).choose_spec⟩

/-- Failure of one diagonal test yields one law on one mesh. Compactness
is applied only after selecting the spacings where this test fails. -/
theorem exists_nonwick_mesh (hν : Mesh.Input ν) (hF : IsNormalized ν F)
    (h : ¬ VanishingFourth ν F) :
    ∃ (a : ℕ → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
      (W : JointDistribution 2 (Fin 2)),
      StrictAnti a ∧ (∀ j, (a j).val ≤ 1) ∧ JointMeshLimit ν F a μ M ∧
      IsSpinLimit ν F a μ M W ∧ ¬ DiagonalWick μ := by
  obtain ⟨f,hf⟩ := not_forall.mp h
  obtain ⟨hp,ht⟩ := not_imp.mp hf
  rw [Filter.tendsto_def] at ht
  obtain ⟨s,hs⟩ := not_forall.mp ht
  obtain ⟨hs₀,hs'⟩ := not_imp.mp hs
  have hbad : ∃ᶠ b in atBot, fourthCumulant (ν.map (F b))
      (EuclideanSpace.single (0 : Fin 2) 1) (fun _ => f) ∉ s := by
    simp only [Filter.Frequently, not_not]
    exact hs'
  obtain ⟨a,hd,ha,hb⟩ := strict_mesh_of_frequently hbad
  obtain ⟨k,μ,M,W,_,hk,hfine,hj,hl⟩ := hν.strict_mesh hF a hd ha
  refine ⟨a ∘ k,μ,M,W,hk,hfine,hj,hl,fun hw => ?_⟩
  have hc := Ratio.tendsto_fourthCumulant hl.convergence
    (EuclideanSpace.single (0 : Fin 2) 1) (fun _ => f)
  rw [hw f hp] at hc
  obtain ⟨j,hj'⟩ := (hc.eventually (eventually_mem_set.mpr hs₀)).exists
  exact hb (k j) hj'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian
end
