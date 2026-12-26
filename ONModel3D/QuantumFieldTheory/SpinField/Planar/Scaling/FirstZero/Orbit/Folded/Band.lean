module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Band

/-! The sampled exterior remains in its fixed band on the selected
tail, uniformly in how its sites are assigned to the copies. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Evolution (Band Fresh)
open Degree (Fits Separated)
open Cloud (Stage smooth_spot spot points Picks)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Probe (assign mem_assign)

variable (U : Tail) {A : Band} {P N : List (Point 2)}

private theorem picked {X : List (Point 2)} (hf : ∀ x ∈ X, x ∈ interior A.set) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ p, Picks (points X a) p → ∀ i ∈ p,
      point a.2 i ∈ A.set ∧ ∃ x ∈ X, dist (point a.2 i) x < A.ρ/8 := by
  have he : ∀ᶠ a in (stage U : Filter Stage), ∀ x ∈ X, ∀ i ∈ (spot x a).support,
      point a.2 i ∈ A.set ∧ dist (point a.2 i) x < A.ρ/8 := by
    refine (eventually_all_finite X.finite_toSet).mpr fun x hx => ?_
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hf x hx))
    have hδ := lt_min hr (div_pos A.pos (by norm_num : (0:ℝ) < 8))
    filter_upwards [((smooth_spot x).mono (cluster_le U)).located _ hδ] with a ha i hi
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (ha i hi)
    exact ⟨hs (Metric.mem_ball.mpr h₁), h₂⟩
  filter_upwards [he] with a ha p hp i hi
  obtain ⟨w,hw,hiw⟩ := hp.mem hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
  exact ⟨(ha x hx i hiw).1, x, hx, (ha x hx i hiw).2⟩

theorem fresh (hf : Fits A P N) (hs : Separated A P N) (c : ℝ) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ p n, Picks (points P a) p → Picks (points N a) n →
      ∀ σ τ, Fresh A false c a.2 (assign p σ) (assign n τ) := by
  obtain ⟨hp,hn⟩ := List.forall_mem_append.mp hf
  filter_upwards [picked U (A := A) hp, picked U (A := A) hn] with a hP hN p n hp hn σ τ
  refine ⟨fun i hi => .inl (hP p hp i.2 (mem_assign hi)).1,
    fun j hj => (hN n hn j.2 (mem_assign hj)).1, ?_⟩
  intro i hi j hj _
  obtain ⟨x,hx,hix⟩ := (hP p hp i.2 (mem_assign hi)).2
  obtain ⟨y,hy,hjy⟩ := (hN n hn j.2 (mem_assign hj)).2
  rw [dist_comm] at hix
  linarith only [hs x hx y hy, hix, hjy, dist_triangle4 x (point a.2 i.2) (point a.2 j.2) y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Folded
