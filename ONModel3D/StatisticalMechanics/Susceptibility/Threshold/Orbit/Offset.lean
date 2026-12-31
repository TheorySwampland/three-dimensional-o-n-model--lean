module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Delay
import Mathlib.Tactic.Linarith

/-! A bounded family with a uniform bound on possible drops has a
nearly constant window along each end of the limiting orbit. Choosing
a late lattice index after each offset is essential here. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter Set
open QuantumFieldTheory.SpinField.Planar.Scaling.Equator

variable {x M : ℕ → ℝ → ℝ} {T L w e t u : ℕ → ℝ} {A D ε : ℝ}

private theorem forward (h : OrderedUpTo x (ε/4)) (hε : 0 < ε)
    (ha : ∀ s : ℝ, ∀ᶠ i in atTop, |x i s| ≤ A) (l : ℝ) :
    ∃ q : ℝ, |q| ≤ A+1 ∧ ∀ᶠ s in atTop, ∃ᶠ i in atTop,
      ∀ v : ℝ, |v-s| ≤ l → |x i v - q| < ε := by
  let S := {z : ℝ | ∃ a : ℝ, ∃ᶠ i in atTop, z < x i a}
  have hlo : -A-1 ∈ S :=
    ⟨0,((ha 0).mono fun _ hi => (sub_lt_self _ zero_lt_one).trans_le (abs_le.mp hi).1).frequently⟩
  have hhi : A ∈ upperBounds S := by
    rintro z ⟨a,he⟩
    obtain ⟨_,hz,hx⟩ := (he.and_eventually (ha a)).exists
    exact hz.le.trans (abs_le.mp hx).2
  have hb : BddAbove S := ⟨A,hhi⟩
  let q := sSup S
  have hq : |q| ≤ A + 1 := abs_le.mpr
    ⟨by linarith only [show -A-1 ≤ q from le_csSup hb hlo],
      (csSup_le ⟨_,hlo⟩ hhi).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hp : 0 < ε/4 := by positivity
  obtain ⟨z,⟨a,hz⟩,ht⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_,hlo⟩)
    (sub_lt_self q hp)
  refine ⟨q,hq,?_⟩
  filter_upwards [eventually_ge_atTop (a+l)] with s hs
  have hu : ∀ᶠ i in atTop, ¬q + ε/4 < x i (s+l) := not_frequently.mp fun hx =>
    (lt_add_of_pos_right q hp).not_ge (le_csSup hb (show _ ∈ S from ⟨s+l,hx⟩))
  refine (hz.and_eventually (hu.and (h a (s+l)))).mono ?_
  intro i hi v hv
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  have hav : a ≤ v := by linarith only [hl,hs]
  have hvs : v ≤ s+l := by linarith only [hu]
  have hx := hi.2.2 a v le_rfl hav hvs
  have hy := hi.2.2 v (s+l) hav hvs le_rfl
  exact abs_lt.mpr ⟨by linarith only [hi.1,ht,hx,hε],
    by linarith only [le_of_not_gt hi.2.1,hy,hε]⟩

private theorem either_end (h : OrderedUpTo x (ε/4)) (hε : 0 < ε)
    (ha : ∀ s : ℝ, ∀ᶠ i in atTop, |x i s| ≤ A) (l : ℝ)
    (hu : Tendsto u atTop atTop ∨ Tendsto u atTop atBot) :
    ∃ q : ℝ, |q| ≤ A+1 ∧ ∀ᶠ j in atTop, ∃ᶠ i in atTop,
      ∀ v : ℝ, |v-u j| ≤ l → |x i v - q| < ε := by
  rcases hu with hu|hu
  · obtain ⟨q,hq,hf⟩ := forward h hε ha l
    exact ⟨q,hq,hu.eventually hf⟩
  let y := fun (i : ℕ) (v : ℝ) => -x i (-v)
  have hy : OrderedUpTo y (ε/4) := by
    intro a b
    filter_upwards [h (-b) (-a)] with i hi v w hv hvw hw
    unfold y
    linarith only [hi (-w) (-v) (neg_le_neg hw) (neg_le_neg hvw) (neg_le_neg hv)]
  have hy' (v : ℝ) : ∀ᶠ i in atTop, |y i v| ≤ A := by
    simpa only [y,abs_neg] using ha (-v)
  obtain ⟨q,hq,hf⟩ := forward hy hε hy' l
  refine ⟨-q,by rwa [abs_neg],?_⟩
  filter_upwards [(tendsto_neg_atBot_atTop.comp hu).eventually hf] with j hj
  refine hj.mono fun i hi v hv => ?_
  have hl : |-v - -u j| ≤ l := by rwa [neg_sub_neg,abs_sub_comm]
  simpa only [y,neg_neg,neg_sub_left,abs_neg,sub_neg_eq_add,add_comm] using hi (-v) hl

/-- The width at a fixed table can be as large as needed. The next
choice is the offset, followed by the original lattice index. -/
theorem flat_offsets (hD : 0 < D) (hb : Quiet.Bounded M) (ht : Window.Transport M T w D)
    (hs : Tables M T L e) (htime : Tendsto t atTop atTop)
    (hu : Tendsto u atTop atTop ∨ Tendsto u atTop atBot) :
    ∃ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ k in atTop, ∃ q ∈ Icc (-B) B,
      ∀ᶠ j in atTop, ∃ᶠ i in atTop,
        ∀ v : ℝ, |v - (t i + u j)| ≤ L k → |M k v - q| < ε := by
  obtain ⟨A,hA⟩ := hb.uniform ht
  refine ⟨A+1,fun ε hε => ?_⟩
  filter_upwards [hA,ordered_offsets hD ht hs htime (by positivity : 0 < ε/4)]
    with k ha h
  obtain ⟨q,hq,hf⟩ := either_end h hε (fun a =>
    (tendsto_atTop_add_const_right atTop a htime).eventually ha) (L k) hu
  refine ⟨q,abs_le.mp hq,?_⟩
  filter_upwards [hf] with j hj
  refine hj.mono fun i hi v hv => ?_
  have he := hi (v-t i) (by rwa [sub_sub])
  simpa only [add_sub_cancel] using he

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
