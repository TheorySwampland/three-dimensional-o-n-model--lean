module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Matching
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Slot

/-! A pure charge uses only open strands. Away from its support,
the complementary fraction of available root slots is bounded by
a single insertion. This identifies the mixed observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open MeasureTheory StatisticalMechanics PhaseDiagram
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (At Draw diagram)
open Current.Field.Pair.Trace (openPiece)
open scoped Classical
set_option synthInstance.maxSize 1024

namespace Matching

variable {V E : Type} {R : Rotor V E} {m : E ⊕ V → ℕ} {K : V → ℕ}
  {P : Stitch (At R m)} (e : Marks (At R m) P K)

theorem inside_of_closed (hd : Tape.distinct e) {h : Tape.Half m}
    (hc : ¬openPiece (diagram P) ((diagram P).piece h)) : internal e h := by
  intro w hw
  refine ⟨fun hp => hc ⟨⟨w,(Tape.tip_iff P w).mpr hp⟩,hw⟩,?_⟩
  rintro x t ht ⟨⟨j,b⟩,he⟩
  have hf : Tape.half e ⟨x,j⟩ b = w := (congrArg Subtype.val he).trans ht
  have hz := (Tape.piece_half e ⟨x,j⟩ b).symm.trans
    ((congrArg (diagram P).piece hf).trans hw)
  exact hc (hz ▸ hd.1 ⟨x,j⟩)

variable [DecidableEq V] [Fintype V] [Fintype E]

theorem complement (hd : Tape.distinct e) (i : V) (hi : K i = 0) (b : V → Bool) :
    1 - leftover e i ≤ Tape.ratio (Pi.single i 1) b P := by
  let f (t : At R m i) := openPiece (diagram P) ((diagram P).piece t.val)
  let g (t : {t : At R m i // ¬f t}) : Slots e i := ⟨t.val,inside_of_closed e hd t.property⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun q : Slots e i => q.val) h)
  have ht := Fintype.card_le_of_injective g hg
  rw [Fintype.card_subtype_compl] at ht
  have hc : 2 * Tape.degree (R := R) (n := m) i ≤
      Fintype.card (Slot.OpenAt P i) + Fintype.card (Slots e i) := by
    change 2 * (Fintype.card (At R m i) / 2) ≤
      Fintype.card {t : At R m i // f t} + Fintype.card (Slots e i)
    omega
  have hc' : (2:ℝ) * Tape.degree (R := R) (n := m) i ≤
      (Fintype.card (Slot.OpenAt P i) : ℝ) + Fintype.card (Slots e i) := by exact_mod_cast hc
  rw [leftover_zero e i hi,Slot.ratio_eq]
  field_simp
  linarith only [hc']

theorem difference (P : Stitch (At R m)) (K : V → ℕ) (i : V) (hi : K i = 0) :
    (∑ e : Marks (At R m) P K, Tape.reward (fun _ => true) e * (1 - leftover e i)) ≤
      Tape.ratio K (fun _ => true) P * Tape.ratio (Pi.single i 1) (fun _ => true) P := by
  rw [Tape.ratio_sum _ K,Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hd : Tape.distinct u
  · exact mul_le_mul_of_nonneg_left (complement u hd i hi _) (Tape.reward_nonneg ..)
  have he := Tape.count_same u (b := fun _ => true) (d := true) (fun _ => rfl)
  rw [ite_eq_right hd,mul_eq_zero] at he
  rw [Tape.reward,he.resolve_right (by positivity),zero_mul,zero_div,zero_mul,zero_mul]

end Matching

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (R : Rotor V E) (x i : V)

private theorem mixed_lower (K : V → ℕ) (A B : V → ℤ)
    (hs : A+B = fun x => Current.Field.Pair.source ((Pi.single i 1 : V → ℕ) x) true)
    (hc : A-B = Matching.positive K) (hi : K i = 0)
    (hA : 0 < R.read (mark A)) (hB : 0 < R.read (mark B)) :
    R.read (mark (A + unit i)) * R.read (mark (B - unit i)) + arrival R i A B ≤
    ∫ ω : Draw R, Tape.ratio K (fun _ => true) ω.2.2 *
      (Tape.ratio (Pi.single i 1) (fun _ => true) ω.2.1 *
       Tape.ratio (Pi.single i 1) (fun _ => true) ω.2.2) ∂Tape.law R := by
  let l : V → ℕ := Pi.single i 1
  let b : V → Bool := fun _ => true
  have hp := Tape.paired_integral R A B l K b b hs hc
  have ht := Matching.return_bound R K i A B l b hs hc hA hB
  refine (Matching.arrival_le R K i A B l b hs hc hA hB).trans (integral_mono ?_ ?_ ?_)
  · refine (hp.1.sub ht.1).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply,Tape.ratio_sum ω.2.2 K b,mul_sub,mul_one,
      Finset.sum_sub_distrib,b]
  · have hr := hp.1.mul_bdd (g := fun ω : Draw R => Tape.ratio l b ω.2.2) (c := 1)
      (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (Tape.ratio_nonneg ..)]
        exact Slot.ratio_le_one ω.2.2 i b)
    refine hr.congr (ae_of_all _ fun ω => ?_)
    change Tape.ratio l b ω.2.1 * Tape.ratio K b ω.2.2 * Tape.ratio l b ω.2.2 =
      Tape.ratio K b ω.2.2 * (Tape.ratio l b ω.2.1 * Tape.ratio l b ω.2.2)
    ring
  · intro ω
    refine (mul_le_mul_of_nonneg_left (Matching.difference ω.2.2 K i hi)
      (Tape.ratio_nonneg l b ω.2.1)).trans_eq ?_
    exact mul_left_comm _ _ _

theorem site_arrival (hxi : x ≠ i)
    (hA : 0 < R.read (mark (double x + unit i)))
    (hB : 0 < R.read (mark (-double x + unit i))) :
    R.moment x 2 * Tape.N R x i + arrival R i (double x + unit i) (-double x + unit i) ≤
    ∫ ω : Draw R, Tape.site ω.2.2 x *
      (Tape.ratio (Pi.single i 1) (fun _ => true) ω.2.1 *
       Tape.ratio (Pi.single i 1) (fun _ => true) ω.2.2) ∂Tape.law R := by
  have hi : Tape.width (Tape.one x) i = 0 := by
    apply ite_eq_right
    rintro ⟨j,hj⟩
    exact hxi hj
  have hx : Tape.second x = double x := by
    funext z
    simp [Tape.second,double,unit,Pi.single_apply]
    split <;> norm_num
  have ht := mixed_lower R i _ _ _ (by
      funext z
      simp only [Pi.add_apply,Pi.neg_apply,Current.Field.Pair.source,unit,Pi.single_apply]
      split <;> simp [XY.Current.Label.sign]
      ring)
    (by
      funext z
      rw [Matching.positive,Tape.at_one,hx]
      simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply]
      ring) hi hA hB
  rw [add_sub_cancel_right,read_neg,add_assoc,← double,mark_add,mark_double,mark_double,
    mul_comm] at ht
  simpa only [Tape.ratio_site,Tape.site,Tape.N,Rotor.moment] using ht

open NonGaussian Threshold
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (gap level)
open Current.Field (rotor periodicMixed periodicSine)

variable {L : Side} {h : ℝ}

theorem sine_formula (hh : 0 ≤ h) (x y : Cube L) :
    (Tape.H (rotor L hh) x y - Tape.N (rotor L hh) x y) / 2 =
      periodicSine L h (y-x) := by
  have hd := two_difference hh x y
  rw [← double,mark_sub,mark_add,mark_double,mark_double] at hd
  exact hd

theorem periodic_site (hh : 0 < h) (x y : Cube L) (hxy : x ≠ y) :
    let U := gap (N := 2) NonGaussian.betaChi (project L) 0 1 h
    let m := level (N := 2) NonGaussian.betaChi (project L) 0 h
    let P := periodicMixed L h (y-x)
    let K := periodicSine L h (y-x)
    let G := rotor L hh.le
    U * ((Tape.H G x y + Tape.N G x y) / 2) -
      (∫ ω : Draw G, Tape.site ω.2.2 x *
        (Tape.ratio (Pi.single y 1) (fun _ => true) ω.2.1 *
          Tape.ratio (Pi.single y 1) (fun _ => true) ω.2.2) ∂Tape.law G)
      ≤ min (U*K) (2*P*K/m) := by
  let G := rotor L hh.le
  have hp := read_pos G (fun _ => hh)
  have ht := site_arrival G x y hxy (hp _) (hp _)
  have he : G.moment x 2 = gap (N := 2) NonGaussian.betaChi (project L) 0 1 h :=
    Field.Trail.periodic_moment hh.le x
  have hk := sine_formula hh.le x y
  rw [he] at ht
  dsimp only
  refine le_trans ?_ (periodic_loss hh x y)
  rw [← hk]
  unfold G at ht
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
