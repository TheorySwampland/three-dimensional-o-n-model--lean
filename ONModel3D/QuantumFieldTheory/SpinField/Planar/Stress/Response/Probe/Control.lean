module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Relabel

/-! A common subgaussian estimate on the complete marked table.
Velocities are measured in units of the physical report spacing, so
the bound is independent of the radius of the ordinary table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior NonGaussian
open Mesh.Root (Nets)


variable {I J : Type} {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {T : Grid.Table I} {U : Grid.Table J}
    {h a B : ℝ} {L : ℝ} {e : J ↪ I}

/-- Rescale the translational speeds but keep all fixed observations. -/
def normal (T : Grid.Table I) (h : ℝ) : Grid.Table I :=
  {T with velocity := fun i d c => Chain.cost h d • T.velocity i d c}

structure Bounds (ν : Grid.Law) (h a B : ℝ) (T : Grid.Table I) : Prop where
  signal : ∀ j, Controlled ν a B (T.signal j)
  velocity : ∀ i d c, Controlled ν a B ((normal T h).velocity i d c)

theorem Bounds.trim (ht : Bounds ν h a B T) (he : Mesh.Root.Trim T U e L) :
    Bounds ν h a B U := by
  constructor
  · rintro ⟨i,c⟩
    rw [he.signal]
    exact ht.signal _
  · intro i d c
    simp only [normal, he.velocity]
    exact ht.velocity _ _ _

theorem Bounds.reroot (ht : Bounds ν h a B T) (i : I) : Bounds ν h a B {T with root := i} :=
  ⟨ht.signal, ht.velocity⟩

theorem ordinary_bounds (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h)
    (W : Grid.Window) (N : Nets) (b : Bool) (w : Nets.Sample) (n : ℕ) (L : ℝ) :
    let D := Grid.Net.variancePrice W N.k
    Bounds ν h (Signal.rate D) (max 2 D) (Root.ordinary N b w W ν n h L) := by
  intro D
  constructor
  · exact fun j => Root.channel_controlled hν W N b w j.1 none j.2
  · intro i d c
    have he : Chain.cost h d * Chain.cost h⁻¹ d = 1 := by
      simp only [Chain.cost]
      split
      · exact mul_inv_cancel₀ hh.ne'
      · simp
    change Controlled ν _ _ (Chain.cost h d • Chain.cost h⁻¹ d •
      Root.channel N b w W ν i.val (some d) c)
    rw [smul_smul, he, one_smul]
    exact Root.channel_controlled hν W N b w i (some d) c

theorem marked_bounds (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (W : Grid.Window) (k : ℕ) (u : Test) :
    ∃ a B : ℝ, 0 < a ∧ 1 ≤ B ∧ ∀ᶠ n in atTop, ∀ h, 0 < h → h ≤ 1 →
      ∀ x ∈ tsupport ⇑u.left, ∀ y ∈ tsupport ⇑u.right, ∀ (N : Nets), N.k = k →
      ∀ b w L, Bounds ν h a B (Root.markedTable N b w W ν z n h L (h^4) x y) := by
  let D := Grid.Net.variancePrice W k
  have hK := u.compact_left.isCompact.union u.compact_right.isCompact
  obtain ⟨a, B, ha, hB, hb⟩ := controlled_extend hν hS hl hK (Signal.rate_pos D)
    ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ D))
  refine ⟨a, B, ha, hB, ?_⟩
  filter_upwards [hb] with n hn h hh hu x hx y hy N hN b w L
  have ht := ordinary_bounds hν hh W N b w n L
  have hc : |h^4| ≤ h^4 := le_of_eq (abs_of_nonneg (by positivity))
  have hd : D = Grid.Net.variancePrice W N.k := by rw [hN]
  rw [hd] at hn
  obtain ⟨h₁, h₂⟩ := hn h hh hu _ hc x (.inl hx) y (.inr hy) _ _ ht.signal ht.velocity
  exact ⟨h₁, h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
