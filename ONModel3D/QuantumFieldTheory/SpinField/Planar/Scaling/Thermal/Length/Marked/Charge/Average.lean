module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Average.Geometry
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! Change the remote label before choosing a high row. In the
two-point sum the second label is held fixed, giving at most one
preimage per label. No record assumption at the inner radius is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Average

open NonGaussian ResidencePower Bridge Qualification
open Encounter (cube mem_cube cube_card)
open Collision (State)
open Return (Active)
open scoped Classical

variable {D r R L : ℕ} {E F : Finset Site} {P : Site → Site → ℝ}
  {δ C ε : ℝ} {ν : State}

private theorem single_sum (hn : ∀ a z, 0 ≤ P a z) (hR : 2 * extent D * r ≤ R) :
    (∑ b ∈ sources R, ∑ x ∈ shell D r, P (x-b) x) ≤
      ∑ a ∈ sinks R, ∑ z ∈ marks r (2*extent D), P a z := by
  rw [Finset.sum_comm, Finset.sum_comm (s := sinks R)]
  refine Finset.sum_le_sum_of_injOn id (fun _ _ _ _ he => he)
    (Finset.image_subset_iff.mpr fun _ hx => shell_mem hx) (fun x hx => ?_)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => hn _ _)
  exact Finset.sum_le_sum_of_injOn (fun b => x-b) (fun _ _ _ _ he => sub_right_inj.mp he)
    (Finset.image_subset_iff.mpr fun _ hb => sink_mem hR hx hb) (fun _ _ => le_rfl)
    (fun _ _ _ => hn _ _)

private theorem pair_sum (hn : ∀ a z, 0 ≤ P a z) (hR : 2 * extent D * r ≤ R)
    (he : E ⊆ near r) (hf : F ⊆ far D r) (ho : ∀ x ∈ E, ∀ y ∈ F, x ≤ y) :
    (∑ b ∈ sources R, ∑ x ∈ E, ∑ y ∈ F, P (y-b) (y-x)) ≤
      (r:ℝ)^3 * ∑ a ∈ sinks R, ∑ z ∈ marks r (2*extent D), P a z := by
  simp_rw [Finset.sum_comm (s := E) (t := F)]
  rw [Finset.sum_comm]
  have hcard : (F.card:ℝ) ≤ (r:ℝ)^3 := by
    exact_mod_cast (Finset.card_le_card hf).trans_eq (far_card D r)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _))
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
  have hy' : y ∈ shell D r := Finset.mem_union_right _ (hf hy)
  refine Finset.sum_le_sum_of_injOn (fun b => y-b) (fun _ _ _ _ h => sub_right_inj.mp h)
    (Finset.image_subset_iff.mpr fun _ hb => sink_mem hR hy' hb) (fun _ _ => ?_)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => hn _ _)
  exact Finset.sum_le_sum_of_injOn (fun x => y-x) (fun _ _ _ _ h => sub_right_inj.mp h)
    (Finset.image_subset_iff.mpr fun x hx => difference_mem (he hx) (hf hy) (ho x hx y hy))
    (fun _ _ => le_rfl) (fun _ _ _ => hn _ _)

theorem combined (hn : ∀ a z, 0 ≤ P a z) (hR : 2 * extent D * r ≤ R)
    (he : E ⊆ near r) (hf : F ⊆ far D r) (ho : ∀ x ∈ E, ∀ y ∈ F, x ≤ y)
    {u : ℝ} (hh : ∀ b ∈ sources R,
      δ * (r:ℝ)^3 * u ≤ (∑ x ∈ shell D r, P (x-b) x) ∨
      δ * (r:ℝ)^6 * u ≤ ∑ x ∈ E, ∑ y ∈ F, P (y-b) (y-x)) :
    (R:ℝ)^3 * (δ * (r:ℝ)^6 * u) ≤
      2 * (r:ℝ)^3 * ∑ a ∈ sinks R, ∑ z ∈ marks r (2*extent D), P a z := by
  have hl (b) (hb : b ∈ sources R) :
      δ * (r:ℝ)^6 * u ≤ (r:ℝ)^3 * (∑ x ∈ shell D r, P (x-b) x) +
        ∑ x ∈ E, ∑ y ∈ F, P (y-b) (y-x) := by
    rcases hh b hb with h|h
    · refine le_add_of_le_of_nonneg ?_
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _)
      exact le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_left h (show 0 ≤ (r:ℝ)^3 by positivity))
    exact le_add_of_nonneg_of_le (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => hn _ _)) h
  have ht := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul, sources, cube_card, Nat.cast_pow,
    Finset.sum_add_distrib, ← Finset.mul_sum] at ht
  exact ht.trans ((add_le_add (mul_le_mul_of_nonneg_left (single_sum hn hR)
    (show 0 ≤ (r:ℝ)^3 by positivity)) (pair_sum hn hR he hf ho)).trans_eq (by ring))

private theorem low (hν : Active ν) (hr : 0 < r) (hC : 0 < C) (hε : 0 < ε)
    {a : Site} (hu : ∀ z ∈ marks r L, background ν a 0 z ≤ C * amplitude ν r)
    (h : ¬ Visit.Selected ν a r L ε) :
    (∑ z ∈ marks r L, background ν a 0 z) ≤
      ε * (C + (2*(L:ℝ)+1)^3) * (r:ℝ)^3 * amplitude ν r := by
  have ha := hν.amplitude_pos r
  let good (z : Site) := ε * amplitude ν r ≤ background ν a 0 z
  let G := (marks r L).filter good
  have hc : (G.card:ℝ) ≤ ε * (r:ℝ)^3 := by
    by_contra! hlarge
    exact h ⟨G,(sector r L).subset (Finset.filter_subset ..),
      hlarge.le,fun _ hz => (Finset.mem_filter.mp hz).2⟩
  have hl (z) (hz : z ∈ marks r L) : background ν a 0 z ≤
      (if good z then C * amplitude ν r else 0) + ε * amplitude ν r := by
    split
    · exact (hu z hz).trans (le_add_of_nonneg_right (by positivity))
    next hh => exact le_add_of_nonneg_of_le le_rfl (not_le.mp hh).le
  have he := Finset.sum_le_sum hl
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at he
  refine he.trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
    (mul_le_mul_of_nonneg_right ((sector r L).card_le hr) (by positivity))).trans_eq (by ring)

theorem select (D : ℕ) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∃ ε > (0:ℝ), ∀ {ν : State} {r R : ℕ} {E F : Finset Site}, Active ν →
      0 < r → 0 < R → 2 * extent D * r ≤ R → E ⊆ near r → F ⊆ far D r →
      (∀ x ∈ E, ∀ y ∈ F, x ≤ y) →
      (∀ b ∈ cube (fun _ => 10*(R:ℤ)) R,
        δ * (r:ℝ)^3 * amplitude ν r ≤ (∑ x ∈ shell D r, background ν (x-b) 0 x) ∨
        δ * (r:ℝ)^6 * amplitude ν r ≤ ∑ x ∈ E, ∑ y ∈ F, background ν (y-b) 0 (y-x)) →
      (∀ x ∈ box (20*R), (R:ℝ) ≤ ‖x‖ → ∀ z ∈ box (2*extent D*r),
        (r:ℤ) ≤ z 0 → background ν x 0 z ≤ C * amplitude ν r) →
      ∃ x ∈ box (20*R), (R:ℝ) ≤ ‖x‖ ∧ x ≤ 0 ∧ Visit.Selected ν x r (2*extent D) ε := by
  let L := 2 * extent D
  let H := C + (2*(L:ℝ)+1)^3
  have hp : 0 < H := by unfold H; positivity
  let ε := δ / (4 * (41:ℝ)^3 * H)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hε, ?_⟩
  intro ν r R E F hν hr hR hgap he hf ho hh hc
  have hn (a z : Site) : 0 ≤ background ν a 0 z := by
    obtain ⟨β,hβ,rfl⟩ := hν
    exact background_nonneg hβ.1 _ _ _
  have ht := combined hn hgap he hf ho hh
  have ha := hν.amplitude_pos r
  by_contra hbad
  have hl (a) (hu : a ∈ sinks R) :
      (∑ z ∈ marks r L, background ν a 0 z) ≤ ε * H * (r:ℝ)^3 * amplitude ν r := by
    obtain ⟨ha₁, ha₂, ha₃⟩ := Finset.mem_filter.mp hu
    refine low hν hr hC hε ?_ (fun h => hbad ⟨a,ha₁,ha₂,ha₃,h⟩)
    intro z hz
    exact hc a ha₁ ha₂ z ((sector r L).1 hz) ((sector r L).2 z hz).2
  have hcard : ((sinks R).card:ℝ) ≤ (41:ℝ)^3 * (R:ℝ)^3 := by
    refine (Nat.cast_le.mpr (Finset.card_le_card
      (show sinks R ⊆ box (20*R) from Finset.filter_subset ..))).trans ?_
    convert StatisticalMechanics.Stiffness.Compact.box_card_le 20 hR using 1
    norm_num
  have hsum := Finset.sum_le_card_nsmul _ _ _ hl
  rw [nsmul_eq_mul] at hsum
  have hlt := ht.trans (mul_le_mul_of_nonneg_left
    (hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) (by positivity))
  have heq : 2 * (r:ℝ)^3 * (41^3 * (R:ℝ)^3 * (ε * H * (r:ℝ)^3 * amplitude ν r)) =
      (R:ℝ)^3 * (δ * (r:ℝ)^6 * amplitude ν r) / 2 := by
    rw [show ε * H = δ / (4 * (41:ℝ)^3) by
      unfold ε
      rw [← div_div, div_mul_cancel₀ _ hp.ne']]
    ring
  exact (half_lt_self (by positivity : 0 < (R:ℝ)^3 * (δ * (r:ℝ)^6 * amplitude ν r))).not_ge
    (hlt.trans_eq heq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Average
