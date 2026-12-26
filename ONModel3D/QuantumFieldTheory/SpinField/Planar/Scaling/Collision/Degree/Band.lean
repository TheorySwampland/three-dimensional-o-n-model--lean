module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Definition

/-! The two exterior groups lie in the interior of a common time
band. On sufficiently small windows every sampled site remains in
the band, with a gap independent of the assignment to replicas. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree

open Filter QFTInfra.Foundation
open Collision.Evolution (Band Fresh)
open Cloud (Stage cluster cluster_le smooth_spot spot points Picks)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Probe (assign mem_assign)
open Pole (tip tip_apply)

theorem band (k : ℕ) {u : ℝ} (hu : 0 < u) (ht : u < 1/4) :
    ∃ A : Band, Fits A (left k u) (right k u) ∧ Separated A (left k u) (right k u) := by
  let A : Band := {
    ρ := u/2
    set := (fun x : Point 2 => x 0) ⁻¹' Set.Ioo (u/2) (1-u/2)
    pos := half_pos hu
    small := by linarith only [ht]
    time := fun _ hx => ⟨hx.1.le, hx.2.le⟩ }
  have ho : IsOpen A.set := isOpen_Ioo.preimage (continuous_apply 0)
  refine ⟨A, ?_, ?_⟩
  · intro x hx
    rw [ho.interior_eq]
    change u/2 < x 0 ∧ x 0 < 1-u/2
    rcases List.mem_append.mp hx with hx | hx <;>
      rw [List.eq_of_mem_replicate hx, Pi.smul_apply, smul_eq_mul, tip_apply, mul_one] <;>
      constructor <;> linarith only [hu, ht]
  · intro x hx y hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy, dist_eq_norm]
    refine le_trans ?_ (norm_le_pi_norm _ 0)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tip_apply, mul_one, Real.norm_eq_abs]
    refine le_trans ?_ (neg_le_abs _)
    change u/2/2 ≤ -(u - (1-u))
    linarith only [ht]

variable {A : Band} {P N : List (Point 2)}

theorem Separated.disjoint (hs : Separated A P N) : P.Disjoint N := by
  intro x hx hy
  exact (half_pos A.pos).not_ge ((hs x hx x hy).trans_eq (dist_self _))

theorem Fits.ne_zero (hf : Fits A P N) : 0 ∉ N := by
  intro h
  exact A.pos.not_ge (A.time 0 (interior_subset (hf 0 (List.mem_append_right P h)))).1

private theorem picked {X : List (Point 2)} (hf : ∀ x ∈ X, x ∈ interior A.set) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ p, Picks (points X a) p → ∀ i ∈ p,
      point a.2 i ∈ A.set ∧ ∃ x ∈ X, dist (point a.2 i) x < A.ρ/8 := by
  have he : ∀ᶠ a in (cluster : Filter Stage), ∀ x ∈ X, ∀ i ∈ (spot x a).support,
      point a.2 i ∈ A.set ∧ dist (point a.2 i) x < A.ρ/8 := by
    refine (eventually_all_finite X.finite_toSet).mpr fun x hx => ?_
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hf x hx))
    have hδ := lt_min hr (div_pos A.pos (by norm_num : (0:ℝ) < 8))
    filter_upwards [((smooth_spot x).mono cluster_le).located _ hδ] with a ha i hi
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (ha i hi)
    exact ⟨hs (Metric.mem_ball.mpr h₁), h₂⟩
  filter_upwards [he] with a ha p hp i hi
  obtain ⟨w,hw,hiw⟩ := hp.mem hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
  exact ⟨(ha x hx i hiw).1, x, hx, (ha x hx i hiw).2⟩

theorem fresh (hf : Fits A P N) (hs : Separated A P N) (c : ℝ) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ p n, Picks (points P a) p → Picks (points N a) n →
      ∀ σ τ, Fresh A false c a.2 (assign p σ) (assign n τ) := by
  filter_upwards [picked (A := A) (X := P) (fun x hx => hf x (List.mem_append_left N hx)),
    picked (A := A) (X := N) (fun x hx => hf x (List.mem_append_right P hx))]
    with a hP hN p n hp hn σ τ
  refine ⟨fun i hi => .inl (hP p hp i.2 (mem_assign hi)).1,
    fun j hj => (hN n hn j.2 (mem_assign hj)).1, ?_⟩
  intro i hi j hj _
  obtain ⟨x,hx,hix⟩ := (hP p hp i.2 (mem_assign hi)).2
  obtain ⟨y,hy,hjy⟩ := (hN n hn j.2 (mem_assign hj)).2
  rw [dist_comm] at hix
  linarith only [hs x hx y hy, hix, hjy, dist_triangle4 x (point a.2 i.2) (point a.2 j.2) y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree
