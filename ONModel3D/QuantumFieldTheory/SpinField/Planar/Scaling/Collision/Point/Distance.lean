module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Definition

/-! Every support site of a probability window can occur in a sample.
Consequently pointwise localization of samples controls all support
sites. Disjoint finite lists of target points then give a positive
gap, which eventually exceeds the tie cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point)
open Replica.Free (Dose)
open scoped Topology

section Picks

variable {I : Type} {W U : List (I →₀ ℝ)} {w : I →₀ ℝ} {i : I} {p : List I}

theorem Prob.nonempty (h : Prob w) : w.support.Nonempty := by
  apply Finset.ne_empty_iff_nonempty.mp
  intro he
  have hh := h.2
  simp only [sum, he, Finset.sum_empty, zero_ne_one] at hh

theorem Probability.pick (h : Probability W) : ∃ p, Picks W p := by
  induction W with
  | nil => exact ⟨[], Picks.nil⟩
  | cons w W ih =>
    obtain ⟨i, hi⟩ := (h w List.mem_cons_self).nonempty
    obtain ⟨p, hp⟩ := ih h.tail
    exact ⟨i :: p, hp.cons hi⟩

theorem Probability.pick_mem (h : Probability W) (hw : w ∈ W) (hi : i ∈ w.support) :
    ∃ p, Picks W p ∧ i ∈ p := by
  induction W with
  | nil => simp at hw
  | cons v W ih =>
    rcases List.mem_cons.mp hw with rfl | hw
    · obtain ⟨p, hp⟩ := h.tail.pick
      exact ⟨i :: p, hp.cons hi, List.mem_cons_self⟩
    · obtain ⟨j, hj⟩ := (h v List.mem_cons_self).nonempty
      obtain ⟨p, hp, hip⟩ := ih h.tail hw
      exact ⟨j :: p, hp.cons hj, List.mem_cons_of_mem _ hip⟩

theorem Picks.split_append (h : Picks (W ++ U) p) :
    Picks W (p.take W.length) ∧ Picks U (p.drop W.length) := by
  have hl := List.forall₂_take W.length h
  have hr := List.forall₂_drop W.length h
  rw [List.take_left] at hl
  rw [List.drop_left] at hr
  exact ⟨hl, hr⟩

end Picks

variable {L : Filter Stage} {P N : Stage → List Dose} {X Y : List (Point 2)}

theorem Packet.support_near (hp : Packet L P X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in L, ∀ w ∈ P a, ∀ i ∈ w.support, ∃ x ∈ X, dist (point a.2 i) x < ε := by
  filter_upwards [hp.prob, hp.located ε he] with a h hloc w hw i hi
  obtain ⟨p, hP, hip⟩ := h.pick_mem hw hi
  have hr := hloc p hP
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hip
  have hj : j.val < X.length := hr.length_eq ▸ j.isLt
  exact ⟨X.get ⟨j.val, hj⟩, List.get_mem _ _, hr.get j.isLt hj⟩

theorem Packet.bounded (hp : Packet L P X) :
    ∃ A : Set (Point 2), IsCompact A ∧ ∀ᶠ a in L, Supported a.2 (P a) A := by
  refine ⟨⋃ x ∈ X, Metric.closedBall x 1, X.finite_toSet.isCompact_biUnion
    (fun x _ => isCompact_closedBall x 1), ?_⟩
  filter_upwards [hp.support_near zero_lt_one] with a h w hw i hi
  obtain ⟨x, hx, hh⟩ := h w hw i hi
  exact Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_closedBall.mpr hh.le⟩

private theorem gap_points (hd : X.Disjoint Y) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ X, ∀ y ∈ Y, t < dist x y := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ X, ∀ y ∈ Y, t < dist x y := by
    refine (eventually_all_finite X.finite_toSet).mpr fun x hx =>
      (eventually_all_finite Y.finite_toSet).mpr fun y hy => ?_
    have hxy : x ≠ y := by
      rintro rfl
      exact hd hx hy
    exact gt_mem_nhds (dist_pos.mpr hxy)
  exact ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists

theorem Packet.gap (hp : Packet L P X) (hn : Packet L N Y) (hd : X.Disjoint Y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ a in L, ∀ w ∈ P a, ∀ v ∈ N a, ∀ i ∈ w.support, ∀ j ∈ v.support,
      ρ ≤ dist (point a.2 i) (point a.2 j) := by
  obtain ⟨t, ht, h⟩ := gap_points hd
  have hρ : 0 < t / 3 := by positivity
  refine ⟨t / 3, hρ, ?_⟩
  filter_upwards [hp.support_near hρ, hn.support_near hρ] with a hu hv w hw v h' i hi j hj
  obtain ⟨x, hx, hix⟩ := hu w hw i hi
  obtain ⟨y, hy, hjy⟩ := hv v h' j hj
  rw [dist_comm] at hix
  linarith only [h x hx y hy, hix, hjy, dist_triangle4 x (point a.2 i) (point a.2 j) y]

theorem Packet.append (hp : Packet L P X) (hn : Packet L N Y) (hl : L ≤ fine)
    (hd : X.Disjoint Y) : Packet L (fun a => P a ++ N a) (X ++ Y) where
  length := by
    filter_upwards [hp.length, hn.length] with a ha hb
    rw [List.length_append, List.length_append, ha, hb]
  prob := by
    filter_upwards [hp.prob, hn.prob] with a ha hb
    exact ha.append hb
  located ε he := by
    filter_upwards [hp.located ε he, hn.located ε he] with a ha hb p h
    obtain ⟨h₁, h₂⟩ := h.split_append
    simpa only [List.take_append_drop] using List.rel_append (ha _ h₁) (hb _ h₂)
  small := by
    obtain ⟨ρ, hρ, hg⟩ := hp.gap hn hd
    have hlim : Tendsto (fun a : Stage => a.1 ^ 2) L (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using
        (((width_limit.mono_left hl).mono_right nhdsWithin_le_nhds).pow 2)
    filter_upwards [hp.small, hn.small, hg, hlim.eventually_le_const hρ,
      width_pos.filter_mono hl] with a ha hb hc hδ ht
    refine List.pairwise_append.mpr ⟨ha, hb, ?_⟩
    intro w hw v hv
    have hz : near a.2 (a.1 ^ 2) w v = 0 := by
      refine Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
      refine Finset.sum_eq_zero fun j hj => mul_eq_zero_of_right _ ?_
      exact ite_eq_left (hδ.trans (hc w hw v hv i hi j hj))
    exact hz.trans_le (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
