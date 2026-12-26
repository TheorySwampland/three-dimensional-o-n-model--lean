module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel.Cell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Pinch

/-! Vanishing of the excess for the pair formed by a point and its reflection in
the first coordinate plane. A positive excess gives a uniformly positive excess in
a small region, contradicting the integrated upper bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Capacity
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {α ε : ℝ} {p q : Space} {L : Filter (ℕ × ℕ)}

/-- The residual two-point function. -/
def excess (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (p q : Space) (R : ℕ) : ℝ := Chain.read i j ν [.pole true p, .pole false q] R -
  2 * Chain.coefficient i j ν R ^ 2 * ‖p - q‖⁻¹ ^ 2

/-- Existence of the circle tables along all common cluster limits. -/
def Generated (h : Threshold.BoundaryState β ν) (i j : Fin N) : Prop :=
  ∀ A : Ultrafilter (ℕ × ℕ), (A : Filter (ℕ × ℕ)) ≤ State.lattice →
    ∀ α : ℝ, 0 < α → Tendsto (fun a : ℕ × ℕ => Chain.coefficient i j ν a.1) A (𝓝 α) →
      HasSoup h i j A α

theorem turn_sub (p q : Space) : ‖turn p - turn q‖ = ‖p - q‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (sum_congr rfl fun l _ => ?_)
  simp only [PiLp.sub_apply, turn]
  split_ifs
  · rw [neg_sub_neg, norm_sub_rev]
  · rfl

theorem no_excess [NeBot L] (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : Chain.IsFree i j ν) (hh : Hit.TubeBound h i j) (hL : L ≤ State.lattice)
    (hc : Tendsto (fun a => Chain.coefficient i j ν a.1) L (𝓝 α))
    (hα : 0 < α) (ht : HasSoup h i j L α) (hp : p 0 < 0)
    (hε : 0 < ε) (he : ∀ᶠ a in L, ε ≤ excess i j ν p (turn p) a.1) : False := by
  have hpq (l) (hl : l ≠ 0) : p l = turn p l := by simp [turn, hl]
  have hne : p 0 ≠ turn p 0 := by
    change p 0 ≠ -p 0
    linarith
  obtain ⟨ρ, hρ, h1⟩ := axial_continuity h hij hf hpq hne (by positivity : 0 < ε / 4)
  let X := ‖p - turn p‖⁻¹ ^ 2
  let c := α ^ 2 * X + ε / 4
  obtain ⟨g, D, x, hx, hr, hu⟩ := exists_cell hp hα hρ
    (show α ^ 2 * X < c from lt_add_of_pos_right _ (by positivity))
  have h2 := (hc.pow 2).mul_const X
  have h3 := h2.eventually (le_mem_nhds (sub_lt_self _ (by positivity : 0 < ε / 8)))
  refine hu.not_ge (upper h hij hh hL hc ht (le_refl g)
    (singleton_subset_iff.mpr hx) (singleton_nonempty _) ?_)
  filter_upwards [(State.lattice_radius.mono_left hL).eventually h1, h3, he]
    with a ha h4 h5 z hz z' hz' u y hv hw
  rw [mem_singleton.mp hz] at hv
  rw [mem_singleton.mp hz'] at hw
  have h6 : ‖Tensor.point a.1 y - turn p‖ ≤ ρ := by
    simpa only [turn_turn] using (turn_sub (turn (Tensor.point a.1 y)) p).trans_le (hr _ hw)
  have h7 := (abs_le.mp (ha u y (hr _ hv) h6)).1
  change α ^ 2 * X - ε / 8 ≤ Chain.coefficient i j ν a.1 ^ 2 * X at h4
  change ε ≤ Chain.read i j ν [.pole true p, .pole false (turn p)] a.1 -
    2 * Chain.coefficient i j ν a.1 ^ 2 * X at h5
  unfold c
  linarith

theorem refine_bad {f : ℕ → ℝ} (hn : ¬ ∀ᶠ R in atTop, f R < ε) :
    ∃ A : Ultrafilter (ℕ × ℕ), (A : Filter (ℕ × ℕ)) ≤ State.lattice ∧
      ∀ᶠ a : ℕ × ℕ in A, ε ≤ f a.1 := by
  have h1 : ∃ᶠ a in State.lattice, ε ≤ f a.1 := by
    intro h2
    exact hn ((State.lattice_iff.mp h2).mono fun _ hR => lt_of_not_ge hR.exists.choose_spec)
  have := frequently_iff_neBot.mp h1
  obtain ⟨A, hA⟩ := Ultrafilter.exists_le (State.lattice ⊓ 𝓟 {a | ε ≤ f a.1})
  exact ⟨A, hA.trans inf_le_left, le_principal_iff.mp (hA.trans inf_le_right)⟩

theorem limit_coefficient (hc : Chain.Positive i j ν) {A : Ultrafilter (ℕ × ℕ)}
    (hL : (A : Filter (ℕ × ℕ)) ≤ State.lattice) :
    ∃ α : ℝ, 0 < α ∧ Tendsto (fun a : ℕ × ℕ => Chain.coefficient i j ν a.1) A (𝓝 α) := by
  obtain ⟨a, b, ha, h2⟩ := hc
  let F := fun a : ℕ × ℕ => Chain.coefficient i j ν a.1
  have hm : Set.Icc a b ∈ A.map F := (State.lattice_radius.mono_left hL).eventually h2
  obtain ⟨α, hα, h3⟩ := isCompact_Icc.ultrafilter_le_nhds (A.map F) (le_principal_iff.mpr hm)
  exact ⟨α, ha.trans_le hα.1, h3⟩

theorem center_upper (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : Chain.IsFree i j ν) (hh : Hit.TubeBound h i j) (ht : Generated h i j)
    (hp : p 0 < 0) (hε : 0 < ε) : ∀ᶠ R in atTop, excess i j ν p (turn p) R < ε := by
  by_contra hn
  obtain ⟨A, hL, he⟩ := refine_bad hn
  obtain ⟨α, hα, hc⟩ := limit_coefficient (hf.positive h hij) hL
  exact no_excess (L := A) h hij hf hh hL hc hα (ht A hL _ hα hc) hp hε he

theorem center_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : Chain.IsFree i j ν) (hh : Hit.TubeBound h i j) (ht : Generated h i j)
    (hp : p 0 < 0) : Tendsto (excess i j ν p (turn p)) atTop (𝓝 0) := by
  have hne : p ≠ turn p := fun he => by
    have h1 : p 0 = -p 0 := congrArg (fun u : Space => u 0) he
    linarith
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [center_upper h hij hf hh ht hp hε,
    Chain.pinch h hij hf _ _ hne _ (half_pos hε)] with R hr hR
  rw [Real.dist_eq, sub_zero, abs_lt]
  refine ⟨?_, hr⟩
  have h1 := hR.1 ⟨0, fun l hl => by simp [turn, hl]⟩
  unfold excess
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel
end
