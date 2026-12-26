module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Definition

/-! Uniformity along the fixed ultrafilter on splitting width and mesh.
If bad points occur arbitrarily close to a physical center, select a bad
point within one mesh unit of the infimal distance at each stage. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial (point unit unit_pos unit_zero)
open scoped Topology

/-- A bound for every moving choice holds simultaneously throughout
the allowed set on a single large event. -/
theorem eventual_uniform {σ : Type*} [Membership Site σ] {S : Stage → σ}
    {H : Stage → Site → Prop}
    (h : ∀ p : Stage → Site, (∀ᶠ a in (cluster : Filter Stage), p a ∈ S a) →
      ∀ᶠ a in (cluster : Filter Stage), H a (p a)) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ i ∈ S a, H a i := by
  by_contra hn
  have hb := Ultrafilter.eventually_not.mpr hn
  have select (a : Stage) : ∃ i, (¬∀ j ∈ S a, H a j) → i ∈ S a ∧ ¬H a i := by
    by_cases he : ∀ j ∈ S a, H a j
    · exact ⟨0,fun hh => (hh he).elim⟩
    obtain ⟨i,hi,hf⟩ := not_forall₂.mp he
    exact ⟨i,fun _ => ⟨hi,hf⟩⟩
  choose p hp using select
  have he := hb.mono fun a ha => hp a ha
  obtain ⟨a,ha,ht⟩ := (he.and (h p (he.mono fun _ hh => hh.1))).exists
  exact ha.2 ht

private theorem select_near (B : Site → Prop) (x : Point 2) (n : ℕ) :
    ∃ i, (∃ j, B j) → B i ∧
      ∀ j, B j → dist (point n i) x < dist (point n j) x + unit n := by
  by_cases hb : ∃ j, B j
  · let D : Set ℝ := {r | ∃ j, B j ∧ dist (point n j) x = r}
    have hm (j : Site) (hj : B j) : dist (point n j) x ∈ D := ⟨j,hj,rfl⟩
    obtain ⟨j,hj⟩ := hb
    have hD : D.Nonempty := ⟨_,hm j hj⟩
    have hd : BddBelow D := by
      refine ⟨0,?_⟩
      rintro _ ⟨i,_,rfl⟩
      exact dist_nonneg
    obtain ⟨_,⟨i,hi,rfl⟩,hlt⟩ :=
      exists_lt_of_csInf_lt hD (lt_add_of_pos_right (sInf D) (unit_pos n))
    exact ⟨i,fun _ => ⟨hi,fun k hk =>
      hlt.trans_le (add_le_add (csInf_le hd (hm k hk)) le_rfl)⟩⟩
  exact ⟨0,fun he => (hb he).elim⟩

/-- A property valid along all representatives of the center holds
eventually in a fixed positive neighborhood of that center. -/
theorem mover_eventual {x : Point 2} {H : Stage → Site → Prop}
    (h : ∀ p : Stage → Site, Tendsto (fun a => point a.2 (p a)) (cluster : Filter Stage) (𝓝 x) →
      ∀ᶠ a in (cluster : Filter Stage), H a (p a)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in (cluster : Filter Stage), ∀ i : Site,
      dist (point a.2 i) x ≤ δ → H a i := by
  by_contra hn
  have bad (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ a in (cluster : Filter Stage), ∃ i, dist (point a.2 i) x ≤ δ ∧ ¬H a i := by
    have hb : ¬∀ᶠ a in (cluster : Filter Stage), ∀ i, dist (point a.2 i) x ≤ δ → H a i :=
      fun he => hn ⟨δ,hδ,he⟩
    refine (Ultrafilter.eventually_not.mpr hb).mono fun _ ha => ?_
    obtain ⟨i,hi,he⟩ := not_forall₂.mp ha
    exact ⟨i,hi,he⟩
  choose p hp using fun a : Stage => select_near (fun i => ¬H a i) x a.2
  have hu := unit_zero (mesh_limit.mono_left cluster_le)
  have ht : Tendsto (fun a => point a.2 (p a)) (cluster : Filter Stage) (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [bad (ε/2) (half_pos hε),hu.eventually_lt_const (half_pos hε)] with a ha hm
    obtain ⟨i,hi,hb⟩ := ha
    exact ((hp a ⟨i,hb⟩).2 i hb).trans
      ((add_lt_add_of_le_of_lt hi hm).trans_eq (add_halves _))
  obtain ⟨a,⟨i,_,hi⟩,ha⟩ := ((bad 1 one_pos).and (h p ht)).exists
  exact (hp a ⟨i,hi⟩).1 ha

theorem mover_uniform {x : Point 2} {F : Stage → Site → ℝ} {c : ℝ}
    (h : ∀ p : Stage → Site, Tendsto (fun a => point a.2 (p a)) (cluster : Filter Stage) (𝓝 x) →
      Tendsto (fun a => F a (p a)) (cluster : Filter Stage) (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in (cluster : Filter Stage), ∀ p : Site,
      dist (point a.2 p) x ≤ δ → |F a p - c| ≤ ε := by
  refine mover_eventual (H := fun a i => |F a i - c| ≤ ε) fun p hp => ?_
  filter_upwards [Metric.tendsto_nhds.mp (h p hp) ε hε] with a ha
  exact le_of_lt (by rwa [Real.dist_eq] at ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
