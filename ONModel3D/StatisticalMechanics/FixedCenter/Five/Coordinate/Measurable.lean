module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Box
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Measurability of the coordinate changes, allowing the total radii
and the observation to vary jointly. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {a b d x : Ω → ℝ}

theorem measurable_phi (hb : Measurable b) (hd : Measurable d) (hx : Measurable x) :
    Measurable (fun ω => phi (b ω) (d ω) (x ω)) :=
  (chi_smooth.continuous.measurable.comp (hx.div hb)).mul
    (chi_smooth.continuous.measurable.comp ((hd.sub hx).div hb))

theorem measurable_clip (hb : Measurable b) (hd : Measurable d) (hx : Measurable x) :
    Measurable (fun ω => clip (b ω) (d ω) (x ω)) :=
  measurable_phi hb hd (measurable_const.max (hd.min hx))

private theorem measurable_integral_Ioc {f : Ω × ℝ → ℝ} (hf : Measurable f)
    (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun ω => ∫ t in Ioc (a ω) (x ω), f (ω, t)) := by
  let S := {p : Ω × ℝ | a p.1 < p.2 ∧ p.2 ≤ x p.1}
  have hs : MeasurableSet S :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hx.comp measurable_fst))
  have he (ω : Ω) : (∫ t in Ioc (a ω) (x ω), f (ω, t)) =
      ∫ t : ℝ, S.indicator f (ω, t) := by
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  simp_rw [he]
  exact ((hf.indicator hs).stronglyMeasurable.integral_prod_right').measurable

theorem measurable_axis (hb : Measurable b) (hd : Measurable d) (hx : Measurable x) :
    Measurable (fun ω => axis (b ω) (d ω) (x ω)) := by
  have hf : Measurable (fun p : Ω × ℝ => (phi (b p.1) (d p.1) p.2)⁻¹) :=
    (measurable_phi (hb.comp measurable_fst) (hd.comp measurable_fst) measurable_snd).inv
  exact (measurable_integral_Ioc hf (hd.div_const 2) hx).sub
    (measurable_integral_Ioc hf hx (hd.div_const 2))

private theorem measurable_radius_pos {c : ℝ} (hc : 0 < c) (hd : Measurable d)
    (hd' : ∀ ω, 0 < d ω) (hx : Measurable x) : Measurable (fun ω => radius c (d ω) (x ω)) := by
  apply measurable_of_Ioi
  intro t
  by_cases ht : 0 < t
  · have he : (fun ω => radius c (d ω) (x ω)) ⁻¹' Ioi t =
        {ω | t < d ω} ∩ {ω | axis c (d ω) t < x ω} := by
      ext ω
      have hr := radius_mem hc (hd' ω) (x ω)
      change t < radius c (d ω) (x ω) ↔ t < d ω ∧ axis c (d ω) t < x ω
      constructor
      · intro h
        have h₁ := h.trans hr.2
        have h₂ := strictMonoOn_axis hc (show t ∈ Ioo 0 (d ω) from ⟨ht, h₁⟩) hr h
        exact ⟨h₁, by rwa [axis_radius hc (hd' ω)] at h₂⟩
      · rintro ⟨h₁, h₂⟩
        apply ((strictMonoOn_axis hc).lt_iff_lt ⟨ht, h₁⟩ hr).mp
        rwa [axis_radius hc (hd' ω)]
    rw [he]
    exact (measurableSet_lt measurable_const hd).inter
      (measurableSet_lt (measurable_axis measurable_const hd measurable_const) hx)
  have he : (fun ω => radius c (d ω) (x ω)) ⁻¹' Ioi t = univ :=
    eq_univ_of_forall fun ω => (not_lt.mp ht).trans_lt (radius_mem hc (hd' ω) _).1
  rw [he]
  exact MeasurableSet.univ

theorem measurable_radius {c : ℝ} (hc : 0 < c) (hd : Measurable d) (hx : Measurable x) :
    Measurable (fun ω => radius c (d ω) (x ω)) := by
  let d' := fun ω => if 0 < d ω then d ω else 1
  have hs := measurableSet_lt (measurable_const (a := (0 : ℝ))) hd
  have hm : Measurable d' := hd.ite hs measurable_const
  have hp (ω : Ω) : 0 < d' ω := by unfold d'; split <;> linarith
  let z := Classical.choice (inferInstance : Nonempty ℝ)
  have he : (fun ω => radius c (d ω) (x ω)) =
      (fun ω => if 0 < d ω then radius c (d' ω) (x ω) else z) := by
    funext ω
    by_cases h : 0 < d ω
    · simp only [d', ite_eq_left h]
    rw [ite_eq_right h, radius, Function.invFunOn, dite_eq_right]
    rintro ⟨y, hy, _⟩
    exact h (hy.1.trans hy.2)
  rw [he]
  exact (measurable_radius_pos hc hm hp hx).ite hs measurable_const

theorem measurable_speed {c : ℝ} (hc : 0 < c) (hd : Measurable d) (hx : Measurable x) :
    Measurable (fun ω => speed c (d ω) (x ω)) :=
  measurable_phi measurable_const hd (measurable_radius hc hd hx)

variable {ι : Type*} {d x : Ω → ι → ℝ}

theorem measurable_encode_comp (hb : Measurable b) (hd : Measurable d) (hx : Measurable x) :
    Measurable (fun ω => encode (b ω) (d ω) (x ω)) :=
  Measurable.of_eval fun i => measurable_axis hb ((measurable_pi_apply i).comp hd)
    ((measurable_pi_apply i).comp hx)

theorem measurable_encode (b : ℝ) (d : ι → ℝ) : Measurable (encode b d) :=
  measurable_encode_comp measurable_const measurable_const measurable_id

theorem measurable_decode_comp {c : ℝ} (hc : 0 < c) (hd : Measurable d) (hx : Measurable x) :
    Measurable (fun ω => decode c (d ω) (x ω)) :=
  Measurable.of_eval fun i => measurable_radius hc ((measurable_pi_apply i).comp hd)
    ((measurable_pi_apply i).comp hx)

theorem measurable_decode {b : ℝ} (hb : 0 < b) (d : ι → ℝ) : Measurable (decode b d) :=
  measurable_decode_comp hb measurable_const measurable_id

theorem measurable_weight_comp [Fintype ι] {c : ℝ} (hc : 0 < c) (hd : Measurable d)
    (hx : Measurable x) : Measurable (fun ω => weight c (d ω) (x ω)) :=
  Finset.measurable_prod _ fun i _ => measurable_speed hc
    ((measurable_pi_apply i).comp hd) ((measurable_pi_apply i).comp hx)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
