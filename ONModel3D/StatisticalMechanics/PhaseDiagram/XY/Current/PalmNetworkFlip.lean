module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetworkTail
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepFlip

/-! Reversing a line preserves its undirected copies. Its two time
directions are exchanged, and every signed reading on it changes sign.
Two different lines can receive equal or opposite choices. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory

variable {ω : Network} {p q : Address} {r s : ℝ}

theorem addressReading_cross (ω : Network) (p : Address) :
    addressReading ω (cross p) = addressReading ω p := by
  rw [addressReading,copyAt_cross,addressReading]

theorem addressReading_flip_of_sameOrbit (coins : Address → Bool) (h : SameOrbit ω p q) :
    addressReading (flipNetwork ω coins) q =
      if flipChoice ω coins p then -addressReading ω q else addressReading ω q := by
  rw [addressReading,copyAt_flipNetwork coins h.2.1,← flipChoice_sameOrbit coins h]
  split
  · rw [reading_turn,Int.cast_neg]
    rfl
  · rfl

theorem HasOrbitAverage.flip (ha : HasOrbitAverage ω p r) (hv : Valid ω)
    (hp : IsAt ω false p) (coins : Address → Bool) :
    HasOrbitAverage (flipNetwork ω coins) (if flipChoice ω coins p then cross p else p)
      (if flipChoice ω coins p then -r else r) := by
  by_cases hf : flipChoice ω coins p = true
  · rw [ite_eq_left hf,ite_eq_left hf]
    constructor
    · refine tendsto_birkhoffAverage_of_neg_tail (a := 0) (b := 0) ?_ ha.2
      refine Eventually.of_forall fun n => ?_
      change -addressReading ω ((predecessor ω)^[n] p) =
        addressReading (flipNetwork ω coins) ((successor ω)^[n] (cross p))
      rw [← (cross_predecessor ω).iterate_right n p,addressReading_cross,
        addressReading_flip_of_sameOrbit coins (sameOrbit_iterate_prev hv hp n),ite_eq_left hf]
    · refine tendsto_birkhoffAverage_of_neg_tail (a := 0) (b := 0) ?_ ha.1
      refine Eventually.of_forall fun n => ?_
      change -addressReading ω ((successor ω)^[n] p) =
        addressReading (flipNetwork ω coins) ((predecessor ω)^[n] (cross p))
      rw [← (cross_successor ω).iterate_right n p,addressReading_cross,
        addressReading_flip_of_sameOrbit coins (sameOrbit_iterate_next hv hp n),ite_eq_left hf]
  · rw [ite_eq_right hf,ite_eq_right hf]
    constructor
    · refine tendsto_birkhoffAverage_of_tail (a := 0) (b := 0) ?_ ha.1
      refine Eventually.of_forall fun n => ?_
      change addressReading ω ((successor ω)^[n] p) =
        addressReading (flipNetwork ω coins) ((successor ω)^[n] p)
      rw [addressReading_flip_of_sameOrbit coins (sameOrbit_iterate_next hv hp n),ite_eq_right hf]
    · refine tendsto_birkhoffAverage_of_tail (a := 0) (b := 0) ?_ ha.2
      refine Eventually.of_forall fun n => ?_
      change addressReading ω ((predecessor ω)^[n] p) =
        addressReading (flipNetwork ω coins) ((predecessor ω)^[n] p)
      rw [addressReading_flip_of_sameOrbit coins (sameOrbit_iterate_prev hv hp n),ite_eq_right hf]

theorem MultipleInfinite.exists_other (hm : MultipleInfinite ω) (p : Address) :
    ∃ q, InfiniteOrbit ω q ∧ ¬SameOrbit ω p q := by
  obtain ⟨x,y,hx,hy,hxy⟩ := hm
  by_cases hpx : SameOrbit ω p x
  · exact ⟨y,hy,fun hpy => hxy (hpx.symm.trans hpy)⟩
  · exact ⟨x,hx,hpx⟩

/-- Keep the second representative fixed and compare the two choices for
the first. Only positivity of the prescribed joint coin events is used. -/
theorem orbitAverage_eq_zero_of_choices (hv : Valid ω)
    (hp : InfiniteOrbit ω p) (hq : InfiniteOrbit ω q) (hpq : ¬SameOrbit ω p q)
    (hr : HasOrbitAverage ω p r) (hs : HasOrbitAverage ω q s)
    {ν : Measure (Address → Bool)}
    (hcoin : ∀ i j : Address, i ≠ j → ∀ a b, 0 < ν {c | c i = a ∧ c j = b})
    (hcommon : ∀ᵐ c ∂ν, CommonInfiniteAverage (flipNetwork ω c)) : r = 0 := by
  have he (a b : Bool) : (if a then -r else r) = (if b then -s else s) := by
    obtain ⟨c,⟨ha,hb⟩,hc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (hcoin _ _ (representative_ne hp hq hpq) a b).ne' (ae_restrict_of_ae hcommon)
    have ht := hc _ _ ((infiniteOrbit_flipNetwork c hp.1).mpr hp)
      ((infiniteOrbit_flipNetwork c hq.1).mpr hq) _ _ (hr.flip hv hp.1 c) (hs.flip hv hq.1 c)
    rwa [flipChoice_of_infinite c hp,flipChoice_of_infinite c hq,ha,hb] at ht
  have h₁ : r = s := by simpa using he false false
  have h₂ : -r = s := by simpa using he true false
  exact eq_zero_of_neg_eq (h₂.trans h₁.symm)

theorem allOrbitAverages_zero_of_choices (hv : Valid ω) (ha : AllOrbitAverages ω)
    {ν : Measure (Address → Bool)}
    (hcoin : ∀ i j : Address, i ≠ j → ∀ a b, 0 < ν {c | c i = a ∧ c j = b})
    (hcommon : ∀ᵐ c ∂ν, CommonInfiniteAverage (flipNetwork ω c)) (hm : MultipleInfinite ω) :
    ∀ p, InfiniteOrbit ω p → HasOrbitAverage ω p 0 := by
  intro p hp
  obtain ⟨q,hq,hpq⟩ := hm.exists_other p
  obtain ⟨r,hr⟩ := ha p hp.1
  obtain ⟨s,hs⟩ := ha q hq.1
  rwa [← orbitAverage_eq_zero_of_choices hv hp hq hpq hr hs hcoin hcommon]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
