module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux

/-! A single compact set of active roots for each velocity test.
It is disjoint from the enlarged magnetic windows. Outside this set
all sufficiently short local chains vanish term by term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian
open Cell Metric Mesh


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {X : Observable} {K : Set (Point 2)} {u : Test}

private theorem uniform_flat {L : Set (Point 2)} (hL : IsCompact L)
    {v : Fin 3 → RealTest} {a : Point 2}
    (h : ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ i, v i y = a i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ o ∈ thickening δ L, Flux.Flat (Flux.field v) o δ a := by
  let U := {y | ∀ i, v i y = a i}
  have hu : L ⊆ interior U := fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨ε, hε, he⟩ := hL.exists_cthickening_subset_open isOpen_interior hu
  refine ⟨ε/2, half_pos hε, fun o ho p hp => ?_⟩
  have ht : p ∈ cthickening (ε/2) (cthickening (ε/2) L) :=
    mem_cthickening_of_dist_le _ _ _ _ (thickening_subset_cthickening _ _ ho)
      (by rwa [dist_eq_norm])
  have hs := cthickening_cthickening_subset (half_pos hε).le (half_pos hε).le L ht
  rw [add_halves] at hs
  have hmem : ∀ᶠ y in 𝓝 p, y ∈ U := mem_interior_iff_mem_nhds.mp (he hs)
  exact hmem.mono fun _ hy => funext hy

/-- A common radius for Taylor expansion and a compact region containing
all roots where any of the three local coefficients may be nonzero. -/
structure Region (u : Test) where
  margin : Buffer u
  carrier : Set (Point 2)
  apart : Exterior margin carrier
  radius : ℝ
  pos : 0 < radius
  small : radius ≤ 1/4
  flat : ∀ o ∉ carrier, ∃ a, Flux.Flat (Flux.field (velocity u.stream)) o radius a

theorem exists_region (u : Test) : Nonempty (Region u) := by
  obtain ⟨d⟩ := exists_buffer u
  obtain ⟨a, ha, hl⟩ := uniform_flat d.compact_left d.inner
  obtain ⟨b, hb, hr⟩ := uniform_flat d.compact_right (v := velocity u.stream) (a := 0) d.outer
  let K := cthickening 1 (tsupport ⇑u.stream)
  let U := thickening a d.left ∪ thickening b d.right
  have hK : IsCompact K := u.compact_stream.isCompact.cthickening
  have hU : IsOpen U := isOpen_thickening.union isOpen_thickening
  have he : Exterior d (K \ U) := by
    refine ⟨hK.inter_right hU.isClosed_compl, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
    · exact fun _ hx hy => hx.2 (Or.inl (self_subset_thickening ha _ hy))
    · exact fun _ hx hy => hx.2 (Or.inr (self_subset_thickening hb _ hy))
  let r : ℝ := min (1/4) (min a b)
  have hs : r ≤ 1/4 := min_le_left _ _
  refine ⟨d, K \ U, he, r, lt_min (by norm_num) (lt_min ha hb), hs, fun o ho => ?_⟩
  by_cases h : o ∈ K
  · have hm : o ∈ U := by_contra (fun hn => ho ⟨h, hn⟩)
    rcases hm with h₁ | h₂
    · exact ⟨_, fun p hp => hl o h₁ p
        (hp.trans ((min_le_right _ _).trans (min_le_left ..)))⟩
    · exact ⟨_, fun p hp => hr o h₂ p
        (hp.trans ((min_le_right _ _).trans (min_le_right ..)))⟩
  · refine ⟨0, fun p hp => ?_⟩
    have hn : p ∉ tsupport ⇑u.stream := fun hh => h
      (mem_cthickening_of_dist_le _ _ _ _ hh (by rw [dist_comm, dist_eq_norm]; linarith))
    exact (velocity_off hn).mono fun _ hy => funext hy

theorem Region.inactive (R : Region u) {o : Point 2} (ho : o ∉ R.carrier)
    {n : ℕ} {x : Fin n → Point 2} (hx : ∀ i, ‖x i-o‖ ≤ R.radius) (b : Fin n → Chain.Label) :
    Flux.coefficient u.stream n x b = 0 ∧
      Chain.weight n (strain (velocity u.stream) o) x b = 0 ∧
      Flux.term (Flux.quadratic (Flux.field (velocity u.stream)) o) n x b = 0 ∧
      Flux.term (Flux.remainder (Flux.field (velocity u.stream)) o) n x b = 0 := by
  obtain ⟨_, he⟩ := R.flat o ho
  exact he.all_zero R.pos.le hx (Flux.close R.small hx) b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local
end
