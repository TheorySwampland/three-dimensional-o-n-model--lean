module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Panel
public import UniqueCFT.Geometry.Sector.Wedge
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A supporting wedge for each tilted disk. The angular reading is
lower semicontinuous by inner approximation with a fixed interior
diamond. Antipodal directions cancel both boost terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open UniqueCFT.Geometry Wedge Sector Filter Set MeasureTheory
open UniqueCFT.Geometry.Cone (vertical tilted)
open scoped Topology Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {N : Network E} {x : E} {T e t ε : ℝ}

def verticalForm (N : Network E) (x : E) (t : ℝ) := height N x (vertical t)

theorem tilt_in_wedge (ht : 0 < t) (he : 0 ≤ ε) (θ : ℝ) :
    cone (tilted ε t θ) ⊆ wedge t 0 θ := by
  intro p hp
  have hc : p ∈ cap t θ := (tilted_zero ht θ) ▸ cone_anti (tilted_mono ht θ he) hp
  refine ⟨hc.2.2, ?_⟩
  rw [projection_light]
  let a := (θ + π) / 2
  have hx : ∃ y : ℝ, Real.cos a - Real.sin a * y ≠ 0 := by
    by_cases h : Real.cos a = 0
    · have hs : Real.sin a ≠ 0 := by
        intro hs
        have hv := Real.sin_sq_add_cos_sq a
        simp [h, hs] at hv
      exact ⟨1, by simp [h, hs]⟩
    · exact ⟨0, by simpa⟩
  obtain ⟨y, hy⟩ := hx
  exact pos_of_mul_pos_left ((sq_pos_of_ne_zero hy).trans_le
    (light_bound hc.1 hc.2.1 _ _ y)) (price_pos hc.1 hc.2.1 y).le

/-- The wedge formula at the fixed past tip. Both first harmonics may
depend on the diameter and on the vector. -/
structure Supports (N : Network E) (x : E) (T e : ℝ) : Prop where
  positive : 0 < T
  member : x ∈ N (cone (vertical T))
  finite : ∀ t, T ≤ t → ∀ θ, FiniteForm (N (wedge t 0 θ)) x
  wedgeForm : ∀ t, T ≤ t → ∃ b c : ℝ, ∀ θ,
    form (N (wedge t 0 θ)) x = t * e / 2 + b * Real.cos θ + c * Real.sin θ

namespace Chart

variable (h : Chart N)

include h

theorem standard_disk {F : Profile} (hf : Transfer.Disk T F) : Standard (N (cone F)) := by
  obtain ⟨a, z, c, ha, hc, rfl⟩ := hf.form
  have he : sector (parabola a z c) a⁻¹ = cone (parabola a z c) := by
    apply sector_eq_cone_of_tail ha
    exact ⟨-2 * a * z, c + a * z ^ 2, 0, fun _ _ => le_of_eq (by unfold parabola; ring)⟩
  rw [← he]
  exact h.standard hc ha (Fits.roof ha _ _)

theorem vertical_mem (hs : Supports N x T e) (ht : T ≤ t) : x ∈ N (cone (vertical t)) :=
  h.mono (cone_anti (Transfer.vertical_disk hs.positive ht).upper) hs.member

theorem tilt_endpoint (hs : Supports N x T e) (ht : T ≤ t) (he : ε ∈ Ioc (0 : ℝ) 1)
    (θ : ℝ) : Admits N x (tilted ε t θ) := by
  have hp := hs.positive.trans_le ht
  have hd := Transfer.tilted_disk hp he θ
  have hx := h.mono (cone_anti hd.upper) (h.vertical_mem hs ht)
  have hb := h.mono (tilt_in_wedge hp he.1.le θ)
  refine ⟨h.standard_disk hd, ?_⟩
  have hu := hs.finite t ht θ
  have hv : ContinuousOn (resolvent (N (cone (tilted ε t θ))) x) (Ioi 0) := by
    apply (Projection.Axis.continuousOn_value _ x).sub
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun _ hs => (add_pos one_pos (mem_Ioi.mp hs)).ne')
  refine integrable_of_le_of_le (hv.aestronglyMeasurable measurableSet_Ioi) ?_ ?_
    (integrable_zero _ _ _) hu
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact resolvent_nonneg hx hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact resolvent_le hb x hs

theorem vertical_endpoint (hs : Supports N x T e) (ht : T ≤ t) :
    Admits N x (vertical t) := by
  rw [← tilted_one t 0]
  exact h.tilt_endpoint hs ht ⟨one_pos, le_rfl⟩ _

omit h in
private theorem disk_cover (ht : 0 < t) (he : ε ∈ Ioc (0 : ℝ) 1) (θ : ℝ) :
    let F := tilted ε t θ
    let V := fun n : ℕ => cone (vertical t) ∪ cone ((1 + 1 / ((n : ℝ) + 1)) • F)
    Covers (cone F) V ∧ ∀ n, V n ⊆ cone F := by
  intro F V
  constructor
  · intro p hp
    obtain ⟨d, hd, hh⟩ := cone_scale_exhaust hp
    refine ⟨_, isOpen_cone _, hh, ?_⟩
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hd] with n hn
    refine Subset.trans (cone_anti ?_) (subset_union_right (s := cone (vertical t)))
    intro y
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hn) (tilted_nonneg ht he.1.le θ y)
  · intro n
    refine union_subset (cone_anti (tilted_le_vertical ht he.2 θ)) (cone_anti ?_)
    intro y
    exact le_mul_of_one_le_left (tilted_nonneg ht he.1.le θ y) (le_add_of_nonneg_right (by positivity))

theorem angle_lower (hs : Supports N x T e) (ht : T ≤ t) (he : ε ∈ Ioc (0 : ℝ) 1) :
    LowerSemicontinuous (fun θ => height N x (tilted ε t θ)) := by
  intro θ y hy
  have hp := hs.positive.trans_le ht
  let d := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let V := fun n => cone (vertical t) ∪ cone ((1 + d n) • tilted ε t θ)
  obtain ⟨hv, hu⟩ := disk_cover hp he θ
  have hi := h.inside (V := V) (isOpen_cone _) (fun _ =>
    (isOpen_cone _).union (isOpen_cone _)) hv
  have hl (n) : N (cone (vertical t)) ≤ N (V n) := h.mono subset_union_left
  have hf := Endpoint.finite (h.vertical_endpoint hs ht)
  have hg := Endpoint.finite (h.tilt_endpoint hs ht he θ)
  have hm := hi.form_limit hl (fun n => h.mono (hu n)) hf hg
  obtain ⟨n, hn⟩ := (hm.eventually_const_lt hy).exists
  have hd : 0 < d n := by unfold d; positivity
  filter_upwards [Metric.ball_mem_nhds θ (mul_pos hd he.1)] with φ hφ
  rw [Metric.mem_ball, Real.dist_eq] at hφ
  have hsub : V n ⊆ cone (tilted ε t φ) :=
    union_subset (cone_anti (tilted_le_vertical hp he.2 φ)) (cone_anti (tilted_close hp he hd hφ.le))
  exact hn.trans_le (form_mono (V := LinearIsometry.id) (fun _ hx => h.mono hsub hx)
    (hf.between hg (hl n) (h.mono (hu n))) (Endpoint.finite (h.tilt_endpoint hs ht he φ)))

theorem disk (ha : Constants N x) (hs : Supports N x T e) : Disk (verticalForm N x) T e := by
  refine ⟨hs.positive, fun _ ht => form_nonneg (h.vertical_mem hs ht), ?_⟩
  intro t ht ε he
  have hp := hs.positive.trans_le ht
  have hv := h.valuation ha
  refine ⟨fun θ => height N x (tilted ε t θ), ?_, (h.angle_lower hs ht he).measurable, ?_⟩
  · refine Transfer.profile_pair hp he hv ?_ (fun _ _ => rfl)
    intro Q hd
    obtain ⟨a, z, c, hb, hc, rfl⟩ := hd.form
    exact h.clipped hv hc hb
      (h.between (ha c hc) (h.vertical_endpoint hs ht) (Fits.roof hb c z).lower hd.upper)
      (ha c hc)
  · intro θ
    have hw (φ) : height N x (tilted ε t φ) ≤ form (N (wedge t 0 φ)) x :=
      form_mono (V := LinearIsometry.id) (fun _ hx => h.mono (tilt_in_wedge hp he.1.le φ) hx)
        (Endpoint.finite (h.tilt_endpoint hs ht he φ)) (hs.finite t ht φ)
    refine (add_le_add (hw θ) (hw (θ + π))).trans_eq ?_
    obtain ⟨_, _, hf⟩ := hs.wedgeForm t ht
    rw [hf, hf, Real.cos_add_pi, Real.sin_add_pi]
    ring

theorem ray (ha : Constants N x) (hs : Supports N x T e) {a Y : ℝ} (hT : T = a + Y) :
    let k := fun b => verticalForm N x (a + b) * Real.sqrt (a + Y) /
      (π * (a + b) * Real.sqrt (b - Y))
    IntegrableOn k (Ioi Y) ∧ (∫ b in Ioi Y, k b) ≤ (a + Y) * e / 2 := by
  apply Disk.ray (F := fun b => verticalForm N x (a + b))
  simpa only [add_sub_cancel, hT] using h.disk ha hs

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
