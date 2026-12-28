module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Chart
public import UniqueCFT.Geometry.Sector.Level.Value
public import UniqueCFT.Geometry.Sector.Level.Fill
public import UniqueCFT.Geometry.Sector.Inward
public import UniqueCFT.Geometry.Sector.Descend
import Mathlib.Analysis.SpecificLimits.Basic

/-! The bounded inverse-radius valuation. Separation on the outward
side follows from positive quadratic roofs lifted in the reciprocal
chart. Uniformity for angular translations comes from a common bound
on the graph trials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Chart

open UniqueCFT.Geometry Wedge Sector Sector.Outward Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {N : Network E} (h : Chart N) {x : E} {c d z : ℝ} {A B F : Profile}

private def liftStep (n : ℕ) := 1 / ((n : ℝ) + 1)
private theorem step_pos (n) : 0 < liftStep n := by unfold liftStep; positivity

include h

private theorem lifted (hc : 0 < c) (hf : Continuous F)
    (hb : ∀ y, F y ∈ Icc c d) (hz : F z = d) (hv : Standard (N (cone F)))
    (t : ℝ) (y : E) :
    Tendsto (fun n => evolution (N (sector (raised z (liftStep n) F) d⁻¹)) t y)
      atTop (𝓝 (evolution (N (cone (Outward.reverse z F))) t y)) := by
  obtain ⟨_, hu⟩ := h.frame z
  have ha := hv.transport (hu (change hc z hf hb))
  have hh : Covers (cone (Outward.reverse z F))
      (fun n => sector (raised z (liftStep n) F) d⁻¹) := by
    intro p hp
    obtain ⟨ε, he, hp'⟩ := raised_exhaust hc hf hb hz hp
    refine ⟨_, isOpen_sector _ _, hp', ?_⟩
    have he' : Tendsto liftStep atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [he'.eventually_le_const he] with n hn
    exact sector_anti (raised_anti z F hn) _
  exact (h.inside (isOpen_cone _) (fun _ => isOpen_sector _ _) hh).motion_limit
    (fun n => h.mono (raised_subset (step_pos n).le))
    (fun n => h.standard (step_pos n) (hc.trans_le ((hb z).1.trans (hb z).2))
      (fit hc z _ hf hb)) ha t y

theorem outward (ha : Constants N x) (hc : 0 < c) (k : Outward c d z A B) :
    height N x (A ⊓ B) + height N x (const d) = height N x A + height N x B := by
  obtain ⟨η, hη, hl, hr⟩ := k.gap
  have hA := hl z (sub_le_self _ hη.le)
  have hB := hr z (le_add_of_nonneg_right hη.le)
  have hAB : (A ⊓ B) z = d := by rw [Pi.inf_apply, hA, hB, inf_idem]
  have hp := h.band ha hc k.both_bound
  have hq := h.band ha hc k.left_bound
  have hu := h.band ha hc k.right_bound
  have hv := ha d (hc.trans_le k.span)
  have hb (y) : const d y ∈ Icc c d := ⟨k.span, le_rfl⟩
  let V (F : Profile) (n : ℕ) := N (sector (raised z (liftStep n) F) d⁻¹)
  have he := ratio_limit (P := V (A ⊓ B)) (Q := V A) (R := V B) (T := V (const d))
    (fun n => h.ratio (step_pos n) (hc.trans_le k.span) (k.corners hc _))
    (h.lifted hc (k.left.min k.right) k.both_bound hAB (Endpoint.standard hp))
    (h.lifted hc k.left k.left_bound hA (Endpoint.standard hq))
    (h.lifted hc k.right k.right_bound hB (Endpoint.standard hu))
    (h.lifted (z := z) hc continuous_const hb rfl (Endpoint.standard hv))
  exact h.pull he (change hc z (k.left.min k.right) k.both_bound)
    (change hc z k.left k.left_bound) (change hc z k.right k.right_bound)
    (change hc z continuous_const hb) hp hq hu hv

theorem inward (ha : Constants N x) {η : ℝ} (hc : 0 < c) (he : 0 < η)
    (hf : Level.Band c d A) (hg : Level.Band c d B) (hA : Continuous A) (hB : Continuous B)
    (hl : ∀ y, z - η ≤ y → A y = c) (hr : ∀ y, y ≤ z + η → B y = c) :
    height N x A + height N x B = height N x (A ⊔ B) + height N x (const c) := by
  have hd := hc.trans_le ((hf.bounds z).1.trans (hf.bounds z).2)
  have ht : 0 < d / η ^ 2 := by positivity
  have hb := inv_pos.mpr ht
  have hv := h.ratio hc ht (inward_corners hc he hf hg hA hB hl hr)
  rw [h.removes hb (F := A) ⟨hA, c, d, hc, hf.bounds⟩,
    h.removes hb (F := B) ⟨hB, c, d, hc, hg.bounds⟩,
    h.removes hb (F := A ⊔ B) ⟨hA.sup hB, c, d, hc, (hf.sup hg).bounds⟩,
    h.removes hb (F := const c) ⟨continuous_const, c, c, hc, fun _ => ⟨le_rfl, le_rfl⟩⟩] at hv
  exact (add_comm _ _).trans (hv.scalar (h.band ha hc (hf.sup hg).bounds)
    (h.band ha hc hg.bounds) (h.band ha hc hf.bounds) (ha c hc)).symm

theorem descend (ha : Constants N x) {V : ℕ → Profile} (hc : 0 < c)
    (hv : ∀ n, Level.Band c d (V n)) (hf : Level.Band c d F)
    (hm : Antitone V) (hl : ∀ y, Tendsto (fun n => V n y) atTop (𝓝 (F y))) :
    Tendsto (fun n => height N x (V n)) atTop (𝓝 (height N x F)) := by
  have hi : Covers (cone F) (fun n => cone (V n)) := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_descend hv hm hl hp
    exact ⟨_, isOpen_cone _, hn, (eventually_ge_atTop n).mono fun _ he => cone_anti (hm he)⟩
  have hd := hc.trans_le ((hf.bounds 0).1.trans (hf.bounds 0).2)
  exact (h.inside (isOpen_cone _) (fun _ => isOpen_cone _) hi).form_limit
    (fun n => h.mono (cone_anti (show V n ≤ const d from fun y => ((hv n).bounds y).2)))
    (fun n => h.mono (cone_anti (show F ≤ V n from fun y =>
      le_of_tendsto (hl y) ((eventually_ge_atTop n).mono fun _ he => hm he y))))
    (Endpoint.finite (ha _ hd)) (Endpoint.finite (h.band ha hc hf.bounds))

theorem cost (ha : Constants N x) (hc : 0 < c) (hd : c ≤ d) :
    Level.OutwardCost (height N x) c d := by
  refine ⟨fun hf hg => h.anti (h.band ha hc hf.bounds) (h.band ha hc hg.bounds),
    fun k => h.outward ha hc k, ?_⟩
  intro η hη
  by_contra! hm
  choose t ht using fun n => hm (liftStep n) (step_pos n)
  choose F hF hv using fun n => (ht n).2
  have hh : Tendsto t atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (ht n).1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨U, hu, he⟩ := h.translate
  have hb {G : Profile} (hG : ∀ y, G y ∈ Icc c d) :
      N (cone (const d)) ≤ N (cone G) ∧ N (cone G) ≤ N (cone (const c)) :=
    ⟨h.mono (cone_anti (fun y => (hG y).2)), h.mono (cone_anti (fun y => (hG y).1))⟩
  have hl := form_orbit (F := fun n => N (cone (F n)))
    (G := fun n => N (cone (fun y => F n (y - t n)))) (U := fun n => U (t n))
    (Endpoint.finite (ha d (hc.trans_le hd))) (Endpoint.finite (ha c hc))
    (fun n => hb (hF n).bounds) (fun n => hb (fun _ => (hF n).bounds _))
    (fun n => he _ _) ((hu x).comp hh)
  obtain ⟨n, hn⟩ := (hl.abs.eventually_lt_const (show |(0 : ℝ)| < η by simpa)).exists
  apply (hv n).not_gt
  rw [abs_sub_comm]
  exact hn

theorem valuation (ha : Constants N x) : Cone.ProfileValue Level.bounded (height N x) := by
  apply Level.Laws.value
  refine ⟨fun hc hf hg => h.anti (h.band ha hc hf.bounds) (h.band ha hc hg.bounds),
    ?_, ?_, h.descend ha⟩
  · intro c d z η A B hc he hf hg hl hr
    exact Level.split_of_continuous (H := height N x) (h.descend ha)
      (h.inward ha) hc he hf hg hl hr
  · intro c d F ε Z hc hd hF _ hε he
    exact Level.fill (h.cost ha hc hd.le) Z hd.le hF hε he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Chart
end
