module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Definition

/-! Strict separation at the prescribed points gives the weak
inequalities needed by the exterior tests on sufficiently small
windows. The single-leg limit is uniform over the inner ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter NonGaussian QFTInfra.Foundation
open Cloud (Stage cluster cluster_le spot points packet_points smooth_spot Picks)
open Harmonic.Spatial (point)
open Collision.Odd (response)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ H B R ζ ζ' ε L : ℝ} {d : ℕ} {X Y : List (Point 2)}

theorem Admits.disjoint (hA : Admits H B d X Y) : X.Disjoint Y := by
  intro x hx hy
  have h := hA.plain x hx x hy
  rw [dist_self] at h
  linarith only [h,hA.pos,hA.large]

theorem Admits.inner (hA : Admits H B d X Y) {v : Point 2} (hv : 0 < ‖v‖) (hw : ‖v‖ ≤ H) :
    ([0,0] ++ X).Disjoint ([v] ++ Y) := by
  intro x hx hy
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at hx hy
  rcases hx with rfl | hx
  · rcases hy with he | hy
    · exact hv.ne (by rw [← he,norm_zero])
    · have h := hA.right 0 hy
      rw [norm_zero] at h
      exact (hA.pos.trans_le hA.large).not_ge h.le
  · rcases hy with rfl | hy
    · exact (hA.left _ hx).not_ge hw
    · exact hA.disjoint hx hy

private theorem center {a : Stage} {p : List Site} {i : Site}
    (hp : Picks (points X a) p) (hi : i ∈ p) : ∃ x ∈ X, i ∈ (spot x a).support := by
  obtain ⟨w,hw,hiw⟩ := hp.mem hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
  exact ⟨x,hx,hiw⟩

private theorem norm_bound (h : ∀ x ∈ X, H < ‖x‖) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ p, Picks (points X a) p →
      ∀ i ∈ p, H ≤ ‖point a.2 i‖ := by
  have ht : ∀ᶠ a in (cluster : Filter Stage), ∀ x ∈ X, ∀ i ∈ (spot x a).support,
      H ≤ ‖point a.2 i‖ := by
    refine (eventually_all_finite X.finite_toSet).mpr fun x hx => ?_
    filter_upwards [((smooth_spot x).mono cluster_le).located _ (sub_pos.mpr (h x hx))]
      with a ha i hi
    have he := ha i hi
    rw [dist_comm] at he
    have hh := dist_triangle x (point a.2 i) 0
    rw [dist_zero_right,dist_zero_right] at hh
    linarith only [hh,he]
  filter_upwards [ht] with a ha p hp i hi
  obtain ⟨x,hx,hix⟩ := center hp hi
  exact ha x hx i hix

private theorem plain_bound (hA : Admits H B d X Y) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ x ∈ X, ∀ y ∈ Y,
      ∀ i ∈ (spot x a).support, ∀ j ∈ (spot y a).support,
        B/4 ≤ dist (point a.2 i) (point a.2 j) := by
  refine (eventually_all_finite X.finite_toSet).mpr fun x hx =>
    (eventually_all_finite Y.finite_toSet).mpr fun y hy => ?_
  have hδ := half_pos (sub_pos.mpr (hA.plain x hx y hy))
  filter_upwards [((smooth_spot x).mono cluster_le).located _ hδ,
    ((smooth_spot y).mono cluster_le).located _ hδ] with a hu hv i hi j hj
  have he := hu i hi
  rw [dist_comm] at he
  linarith only [he,hv j hj,dist_triangle4 x (point a.2 i) (point a.2 j) y]

theorem Admits.exterior (hA : Admits H B d X Y) :
    ∀ᶠ a in (cluster : Filter Stage), Odd.Exterior a.2 H B d (points X a) (points Y a) := by
  have hp := (packet_points X).mono cluster_le
  have hn := (packet_points Y).mono cluster_le
  filter_upwards [hp.prob,hn.prob,norm_bound hA.left,norm_bound hA.right,plain_bound hA]
    with a h₁ h₂ hl hr he
  refine ⟨h₁,h₂,fun p q hP hN =>
    ⟨hA.pos,hA.large,?_,?_,hl p hP,hr q hN,?_⟩⟩
  · rw [hP.length_eq,points,List.length_map]
    exact hA.lengthX
  · rw [hN.length_eq,points,List.length_map]
    exact hA.lengthY
  · intro i hi j hj
    obtain ⟨x,hx,hix⟩ := center hP hi
    obtain ⟨y,hy,hjy⟩ := center hN hj
    exact he x hx y hy i hix j hjy

theorem Admits.source (hA : Admits H B d X Y) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) {b : ℕ → ℝ} (hc : CollisionLaw μ Δ b)
    {w : Ring.Wall} (hx : w.gap 0 < 0) (hw : ∀ u ∈ X ++ Y, 0 < w.gap u)
    (hL : |response ν z Δ B [0] [] X Y| ≤ R) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ Source ν z Δ H R ζ ε B d X Y (response ν z Δ B [0] [] X Y) := by
  obtain ⟨ζ,hζ,hs⟩ := Odd.uniform_single h hg hc B hx hw hA.disjoint hε
  exact ⟨ζ,hζ,(hA.exterior.and hs).mono fun _ ha => ⟨ha.1,hL,ha.2⟩⟩

theorem Source.shrink (h : Source ν z Δ H R ζ ε B d X Y L) (hζ : ζ' ≤ ζ) :
    Source ν z Δ H R ζ' ε B d X Y L :=
  h.mono fun _ ha => ⟨ha.1,ha.2.1,fun p hp => ha.2.2 p (hp.trans hζ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
