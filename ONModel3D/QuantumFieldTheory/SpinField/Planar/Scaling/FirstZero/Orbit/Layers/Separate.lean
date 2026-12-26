module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Separate

/-! A zero unit reading removes the group at the origin. The reflected
pair is evaluated at its actual separation on the chosen tail. The
exterior only needs bounded mass and distance from the separating plane
and from labels of the opposite sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage mesh_limit Pos one spot)
open Lower (mass wall exterior_side separated_square_on)
open NonGaussian.Harmonic.Spatial (point unit_zero)
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {Γ : Ring.Gauge} {U : Tail}

theorem cap_of_separated_at {k : ℕ} (h : SampleAt ν S z μ Γ U) (hz : unitReading μ k = 0)
    {d δ M : ℝ} (hd : 0 < d) (hδ : 0 < δ) {P N : Stage → List Dose} {l : ℕ}
    (hb : ∀ᶠ a in (stage U : Filter Stage), (P a).length + (N a).length = l ∧
      Pos (P a) ∧ Pos (N a) ∧
      (∀ u ∈ P a ++ N a, mass u ≤ M ∧ ∀ i ∈ u.support, d + δ ≤ point a.2 i 0) ∧
      (∀ u ∈ P a, ∀ v ∈ N a, ∀ i ∈ u.support, ∀ j ∈ v.support,
        δ ≤ dist (point a.2 i) (point a.2 j))) :
    Tendsto (fun a : Stage => (Cloud.table ν z a.2 (List.replicate k (spot 0 a) ++ P a) (N a)).re)
      (stage U : Filter Stage) (𝓝 0) := by
  have hw : (wall d).gap 0 < 0 := sub_neg.mpr hd
  have hi (n : ℕ) (i : Site) (h : d + δ ≤ point n i 0) : δ ≤ (wall d).gap (point n i) :=
    le_sub_iff_add_le'.mpr h
  have hp := ((Cloud.smooth_spot 0).replicate k).mono (cluster_le U)
  have he := Cloud.ne_mirror_of_neg hw
  have ht := one_collision_on hp hp (stage_le U) h.toSnapshot he
  rw [h.toSnapshot.reading_zero hz he] at ht
  have hm := mesh_limit.mono_left (cluster_le U)
  refine Cloud.tendsto_zero_of_cauchy
    (u := fun a : Stage => one ν z a.2 (wall d).axis ((wall d).height a.2)
      (P a) (N a) (P a) (N a)) ht ?_ ?_
  · obtain ⟨C,hC⟩ := separated_square_on h.toSeparatedBound hδ (wall d) M l
    refine ⟨C, ?_⟩
    filter_upwards [hb, hm.eventually hC] with a ha hs
    obtain ⟨hl, hP, hN, hmass, hsep⟩ := ha
    exact hs _ _ hl hP hN
      (fun u hu => ⟨(hmass u hu).1, fun i hj => hi _ i ((hmass u hu).2 i hj)⟩) hsep
  have h₀ : ∀ u ∈ List.replicate k (0 : Point 2), (wall d).gap u < 0 :=
    List.forall_mem_replicate.mpr (.inr hw)
  filter_upwards [hb, hp.other (cluster_le U) h₀, (unit_zero hm).eventually_le_const hδ]
    with a ha ho hu
  have hw' : ∀ u ∈ P a ++ N a, ∀ i ∈ u.support, δ ≤ (wall d).gap (point a.2 i) :=
    fun u hv i hj => hi _ _ ((ha.2.2.2.1 u hv).2 _ hj)
  obtain ⟨hP, hN⟩ := List.forall_mem_append.mp hw'
  exact Cloud.single_cauchy h.free z a.2 ho Cloud.InSet.nil
    (exterior_side hu hP) (exterior_side hu hN)

theorem cap_of_separated {k : ℕ} (h : Sample ν S z μ Δ U) (hz : unitReading μ k = 0)
    {d δ M : ℝ} (hd : 0 < d) (hδ : 0 < δ) {P N : Stage → List Dose} {l : ℕ}
    (hb : ∀ᶠ a in (stage U : Filter Stage), (P a).length + (N a).length = l ∧
      Pos (P a) ∧ Pos (N a) ∧
      (∀ u ∈ P a ++ N a, mass u ≤ M ∧ ∀ i ∈ u.support, d + δ ≤ point a.2 i 0) ∧
      (∀ u ∈ P a, ∀ v ∈ N a, ∀ i ∈ u.support, ∀ j ∈ v.support,
        δ ≤ dist (point a.2 i) (point a.2 j))) :
    Tendsto (fun a : Stage => (Cloud.table ν z a.2 (List.replicate k (spot 0 a) ++ P a) (N a)).re)
      (stage U : Filter Stage) (𝓝 0) :=
  cap_of_separated_at h.general hz hd hδ hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
