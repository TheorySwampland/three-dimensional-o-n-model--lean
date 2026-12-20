module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Gap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Latitude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Quadratic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.LengthReduction

/-! A shorter ergodic state forces a whole interval near the maximum,
continuity/sphere.md, lines 56–72. Use the zero of the quadratic at
the shorter radius. Uniqueness on the maximal sphere fixes its reading
when the constrained coordinate is prescribed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Length

open Set

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

theorem reading_eq_of_maximum (hβ : 0 < β) (P : Polynomial ℝ) {ν ρ : Family N β}
    (hn : radius ν = spontaneousMagnetization N β) (hr : radius ρ = spontaneousMagnetization N β)
    (he : coord j ν = coord j ρ) : reading j P ν = reading j P ρ := by
  obtain ⟨U,hU,hV⟩ := exists_fix_of_norm_eq j (x := magnetization ν.val)
    (y := magnetization ρ.val) (hn.trans hr.symm) he
  have hu : ∀ x, U x j = x j := by
    intro x
    have h := U.inner_map_map (pole j) x
    rwa [hU,inner_pole,inner_pole] at h
  have ht : turn U ν = ρ := by
    apply Subtype.ext
    exact (maximal_phase hβ ρ.property.2.1 ρ.property.1 hr).2 _
      (turn U ν).property.2.1 (turn U ν).property.1 ((magnetization_rotate U ν.val).trans hV)
  rw [← reading_turn hu P ν,ht]

/-- Only the degree two reading is needed at zero magnetization. -/
def SecondReading (β : ℝ) (j : Fin N) : Prop :=
  ∃ P : Polynomial ℝ, (∀ t ∈ Icc (-1 : ℝ) 1, P.eval t = second N t) ∧
    PositiveReading β j P ∧ ∀ ν : Family N β, radius ν = 0 → reading j P ν = 0

variable [CompactMarginals N β]

theorem HasMarks.shorter (hm : HasMarks β i j) (hij : i ≠ j)
    (hN : 1 < N.val) (hβ : 0 < β) (hs : SecondReading β j) (ν : Family N β)
    (hlt : radius ν < spontaneousMagnetization N β) :
    ∃ d < spontaneousMagnetization N β, Ico d (spontaneousMagnetization N β) ⊆
      range (radius (N := N) (β := β)) := by
  obtain ⟨P,hP,ha,hz⟩ := hs
  let r := radius ν
  let m := spontaneousMagnetization N β
  have hr : 0 ≤ r := norm_nonneg _
  have hm₀ : 0 < m := hr.trans_lt hlt
  have hn : 1 < (N.val : ℝ) := by exact_mod_cast hN
  have hn' : 1 < Real.sqrt N.val := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hn
  let b := r / Real.sqrt N.val
  have hb : 0 ≤ b := div_nonneg hr (Real.sqrt_nonneg _)
  have hbr : b ≤ r := div_le_self hr hn'.le
  have hbm : b < m := hbr.trans_lt hlt
  obtain ⟨q,hq,_,hrq⟩ := exists_aligned hij ν hb hbr
  obtain ⟨p,hp,_,hrp⟩ := endpoint hij hb hbm.le
  have hzero : reading j P q = 0 := by
    rcases hr.eq_or_lt with h | h
    · exact hz q (hrq.trans h.symm)
    obtain ⟨a,_,he⟩ := ha q (h.trans_eq hrq.symm)
    have hmem : b/r ∈ Icc (-1 : ℝ) 1 :=
      ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (div_nonneg hb h.le),(div_le_one h).mpr hbr⟩
    rw [he,hq,hrq,hP _ hmem,second_scale,div_self h.ne',one_pow,sub_self,zero_div,mul_zero]
  have hneg : reading j P p < 0 := by
    obtain ⟨a,ha',he⟩ := ha p (hm₀.trans_eq hrp.symm)
    have hmem : b/m ∈ Icc (-1 : ℝ) 1 :=
      ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (div_nonneg hb hm₀.le),(div_le_one hm₀).mpr hbm.le⟩
    have hsq := pow_lt_one₀ (div_nonneg hr hm₀.le) ((div_lt_one hm₀).mpr hlt) two_ne_zero
    rw [he,hp,hrp,hP _ hmem,second_scale]
    exact mul_neg_of_pos_of_neg ha' (div_neg_of_neg_of_pos (sub_neg.mpr hsq) (sub_pos.mpr hn))
  obtain ⟨d,hd,hI⟩ := hm.point_interval hij hb hq (hneg.trans_eq hzero.symm)
    (fun ρ hρ hrρ => reading_eq_of_maximum hβ P hrρ hrp (hρ.trans hp.symm))
  refine ⟨d,hd,fun l hl => ?_⟩
  obtain ⟨_,_,ρ,_,_,_,he⟩ := hI l hl
  exact ⟨ρ,he⟩

theorem HasMarks.equal_length (hm : HasMarks β i j) (hij : i ≠ j)
    (hN : 1 < N.val) (hβ : 0 < β) (hs : SecondReading β j) (hh : HighReadings β j)
    (ν : Family N β) : radius ν = spontaneousMagnetization N β := by
  refine (radius_le ν).eq_or_lt.resolve_right fun hlt => ?_
  obtain ⟨d,hd,hi⟩ := hm.shorter hij hN hβ hs ν hlt
  exact hm.no_interval hij hh ((show 0 ≤ radius ν from norm_nonneg _).trans_lt hlt) hd hi

theorem HasMarks.classifies (hm : HasMarks β i j) (hij : i ≠ j)
    (hN : 1 < N.val) (hβ : 0 < β) (hs : SecondReading β j) (hh : HighReadings β j) :
    ClassifiesPhases β (maximalPhase (N := N) hβ) :=
  (maximalPhase_classifies_iff N hβ).mpr fun ν hν =>
    hm.equal_length hij hN hβ hs hh ⟨ν,hν⟩

end Length

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
