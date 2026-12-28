module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Correlation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Double

/-! The centered difference of the four-leg observation and two
single insertions. The local estimate retains the exact overlap
weight. The separated estimate charges only the two sine kernels
and the discrepancies in the two orders of insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open MeasureTheory StatisticalMechanics PhaseDiagram
open Susceptibility.Average (Rotor)
open Current.Field.Pair
open Current.Field.Pair.Tape (Draw)
open scoped Classical
set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (R : Rotor V E) (U : ℝ) (x y : V)

def centered (ω : Draw R) := Tape.site ω.2.2 x - 2 * U * Second.single R x ω + U ^ 2

theorem centered_bound (ω : Draw R) :
    ‖centered R U x ω‖ ≤ 1 + |2 * U| + U ^ 2 := by
  have hs : ‖Tape.site ω.2.2 x‖ ≤ 1 := by
    change ‖(Tape.pattern ω.2.2).site x‖ ≤ 1
    rw [Real.norm_of_nonneg ((Tape.pattern ω.2.2).site_nonneg x)]
    exact (Tape.pattern ω.2.2).site_le x
  have ht : ‖Second.single R x ω‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Second.single_nonneg x R ω)]
    exact Second.single_le x R ω
  unfold centered
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add hs ?_)) (Real.norm_of_nonneg (sq_nonneg U)).le)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ht

theorem centered_integrable :
    Integrable (centered R U x) (Tape.law R) :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    _ (ae_of_all _ (centered_bound R U x))

theorem centered_pair :
    Integrable (fun ω => centered R U x ω * centered R U y ω) (Tape.law R) :=
  (centered_integrable R U x).mul_bdd (centered_integrable R U y).aestronglyMeasurable
    (ae_of_all _ (centered_bound R U y))

theorem site_integrable :
    Integrable (fun ω : Draw R => Tape.site ω.2.2 x) (Tape.law R) := by
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    1 (ae_of_all _ fun ω => ?_)
  change ‖(Tape.pattern ω.2.2).site x‖ ≤ 1
  rw [Real.norm_of_nonneg ((Tape.pattern ω.2.2).site_nonneg x)]
  exact (Tape.pattern ω.2.2).site_le x

theorem centered_zero_of_moment (hx : R.moment x 2 = U) :
    (∫ ω, centered R U x ω ∂Tape.law R) = 0 := by
  have ht := Second.once x R
  unfold centered
  erw [integral_add ((site_integrable R x).sub (ht.1.const_mul (2*U))) (integrable_const (U^2)),
    integral_sub (site_integrable R x) (ht.1.const_mul _),integral_const_mul,ht.2,
    integral_const,probReal_univ,one_smul,Tape.right_mean,hx]
  ring

def mixed_mean := ∫ ω : Draw R, Tape.site ω.2.2 x * Second.single R y ω ∂Tape.law R

def product_mean := ∫ ω, Second.single R x ω * Second.single R y ω ∂Tape.law R

theorem mixed_integrable :
    Integrable (fun ω : Draw R => Tape.site ω.2.2 x * Second.single R y ω) (Tape.law R) :=
  (site_integrable R x).mul_bdd (Second.once y R).1.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Second.single_nonneg y R ω)]
      exact Second.single_le y R ω)

theorem product_integrable :
    Integrable (fun ω => Second.single R x ω * Second.single R y ω) (Tape.law R) :=
  (Second.once x R).1.mul_bdd (Second.once y R).1.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Second.single_nonneg y R ω)]
      exact Second.single_le y R ω)

theorem centered_expand (hx : R.moment x 2 = U) (hy : R.moment y 2 = U) :
    (∫ ω, centered R U x ω * centered R U y ω ∂Tape.law R) =
      (Tape.overlap R).pair x y - 2 * U * (mixed_mean R x y + mixed_mean R y x) +
        4 * U ^ 2 * product_mean R x y - U ^ 4 := by
  have hs : Integrable (fun ω : Draw R => Tape.site ω.2.2 x * Tape.site ω.2.2 y)
      (Tape.law R) := (Tape.overlap R).integrable_pair x y
  have hm := (mixed_integrable R x y).add (mixed_integrable R y x)
  have hp := hs.sub (hm.const_mul (2 * U))
  have hq := hp.add ((product_integrable R x y).const_mul (4 * U ^ 2))
  have hc := (centered_integrable R U x).add (centered_integrable R U y)
  have he (ω : Draw R) :
      centered R U x ω * centered R U y ω =
        Tape.site ω.2.2 x * Tape.site ω.2.2 y -
          2 * U * (Tape.site ω.2.2 x * Second.single R y ω +
            Tape.site ω.2.2 y * Second.single R x ω) +
          4 * U ^ 2 * (Second.single R x ω * Second.single R y ω) +
          U ^ 2 * (centered R U x ω + centered R U y ω) - U ^ 4 := by
    unfold centered
    ring
  simp_rw [he]
  erw [integral_sub (hq.add (hc.const_mul (U ^ 2))) (integrable_const (U^4)),
    integral_add hq (hc.const_mul (U ^ 2)),
    integral_add hp ((product_integrable R x y).const_mul _),
    integral_sub hs (hm.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add (mixed_integrable R x y) (mixed_integrable R y x),
    integral_add (centered_integrable R U x) (centered_integrable R U y),
    centered_zero_of_moment _ _ _ hx,centered_zero_of_moment _ _ _ hy,
    integral_const,probReal_univ,one_smul,zero_add,mul_zero,add_zero]
  rfl

theorem reflected_moments :
    Tape.H R y x = Tape.H R x y ∧ Tape.N R y x = Tape.N R x y := by
  constructor
  · have he := read_neg R (double x - double y)
    rw [neg_sub,mark_sub,mark_sub,mark_double,mark_double] at he
    exact he
  rw [Tape.N,Tape.N,mul_comm]

theorem interval :
    Tape.N R x y ≤ R.moment x 2 * R.moment y 2 ∧
      R.moment x 2 * R.moment y 2 ≤ Tape.H R x y := by
  have he := charge_split R _ _ (double_nonneg x) (double_nonneg y)
  rw [mark_add,mark_sub,mark_double,mark_double] at he
  exact he

private theorem combine {U a b t N H d e p : ℝ}
    (hu : 0 ≤ U) (ha : U * ((H+N)/2) - a ≤ d) (hb : U * ((H+N)/2) - b ≤ e)
    (ht : t ≤ ((H+N)/2 + U*U)/2) :
    p - 2 * U * (a+b) + 4*U^2*t - U^4 ≤
      p - U^2 * (H+N) + U^4 + 2*U*d + 2*U*e := by
  linarith only [mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hu,
    mul_le_mul_of_nonneg_left ht (sq_nonneg U)]

private theorem square_loss {H N U : ℝ} (hn : N ≤ U * U) (hh : U * U ≤ H) :
    (H^2+N^2)/2 - U^2*(H+N) + U^4 ≤ 2*((H-N)/2)^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hh)]

private theorem overlap_loss {H N U : ℝ} (hh : U * U ≤ H) :
    -U^2 * (H+N) + U^4 + 2*U*(U*((H-N)/2)) + 2*U*(U*((H-N)/2)) ≤
      6*U^2*((H-N)/2) := by
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg U),sq_nonneg (U^2)]

open NonGaussian Threshold
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (gap level)
open Current.Field (rotor periodicMixed periodicSine)

variable {L : Side} {h : ℝ}

theorem centered_zero (hh : 0 < h) (x : Cube L) :
    (∫ ω, centered (rotor L hh.le) (gap (N := 2) NonGaussian.betaChi (project L) 0 1 h) x ω
      ∂Tape.law (rotor L hh.le)) = 0 :=
  centered_zero_of_moment _ _ _ (Field.Trail.periodic_moment hh.le x)

private theorem off (hh : 0 < h) (x y : Cube L) (hxy : x ≠ y) :
    let U := gap (N := 2) NonGaussian.betaChi (project L) 0 1 h
    let m := level (N := 2) NonGaussian.betaChi (project L) 0 h
    let G := rotor L hh.le
    let d (x y : Cube L) := min (U * periodicSine L h (y-x))
      (2 * periodicMixed L h (y-x) * periodicSine L h (y-x) / m)
    (∫ ω, centered G U x ω * centered G U y ω ∂Tape.law G) ≤
      (Tape.overlap G).pair x y - U^2 * (Tape.H G x y + Tape.N G x y) + U^4 +
        2*U*d x y + 2*U*d y x := by
  intro U m G d
  have hu : 0 ≤ U := by
    have hp := read_pos (rotor L hh.le) (fun _ => hh) (double x)
    rw [two_moment] at hp
    exact hp.le
  have hx : G.moment x 2 = U := Field.Trail.periodic_moment hh.le x
  have hy : G.moment y 2 = U := Field.Trail.periodic_moment hh.le y
  have ha : U * ((Tape.H G x y + Tape.N G x y)/2) - mixed_mean G x y ≤ d x y :=
    periodic_site hh x y hxy
  have hb : U * ((Tape.H G y x + Tape.N G y x)/2) - mixed_mean G y x ≤ d y x :=
    periodic_site hh y x hxy.symm
  have hm := reflected_moments G x y
  rw [hm.1,hm.2] at hb
  have ht := second_bound G x y hxy
  rw [hx,hy] at ht
  rw [centered_expand G U x y hx hy]
  exact combine hu ha hb ht

private theorem diagonal_bound (hx : R.moment x 2 = U) (hu : 0 ≤ U) :
    (∫ ω, centered R U x ω * centered R U x ω ∂Tape.law R) ≤
      (Tape.overlap R).pair x x + 4 * U^2 := by
  have hm : 0 ≤ mixed_mean R x x := integral_nonneg fun ω =>
    mul_nonneg ((Tape.pattern ω.2.2).site_nonneg _) (Second.single_nonneg x R ω)
  have ht : product_mean R x x ≤ 1 := by
    refine (integral_mono (product_integrable R x x) (integrable_const (1:ℝ))
      (fun ω => ?_)).trans_eq ?_
    · exact (mul_le_mul (Second.single_le x R ω) (Second.single_le x R ω)
        (Second.single_nonneg x R ω) zero_le_one).trans_eq (one_mul 1)
    · rw [integral_const,probReal_univ,one_smul]
  rw [centered_expand R U x x hx hx]
  linarith only [mul_nonneg hu hm,mul_le_mul_of_nonneg_left ht (sq_nonneg U),
    sq_nonneg (U^2)]

theorem near (hh : 0 < h) (x y : Cube L) :
    let U := gap (N := 2) NonGaussian.betaChi (project L) 0 1 h
    let G := rotor L hh.le
    (∫ ω, centered G U x ω * centered G U y ω ∂Tape.law G) +
        Tape.repeated ![x,y] G ≤
      2 * (Tape.overlap G).pair x y + 6 * U^2 * periodicSine L h (y-x) +
        4 * U^2 * (if x = y then 1 else 0) := by
  intro U G
  have hu : 0 ≤ U := by
    have hp := read_pos (rotor L hh.le) (fun _ => hh) (double x)
    rw [two_moment] at hp
    exact hp.le
  have hx : G.moment x 2 = U := Field.Trail.periodic_moment hh.le x
  have hy : G.moment y 2 = U := Field.Trail.periodic_moment hh.le y
  have hi := interval G x y
  rw [hx,hy] at hi
  have hp : Tape.repeated ![x,y] G ≤ (Tape.overlap G).pair x y :=
    Tape.repeated_bound ![x,y] G
  have hk : (Tape.H G x y - Tape.N G x y)/2 = periodicSine L h (y-x) :=
    sine_formula hh.le x y
  by_cases he : x = y
  · subst y
    rw [ite_eq_left rfl,← hk]
    have ht := mul_nonneg (sq_nonneg U)
      (div_nonneg (sub_nonneg.mpr (hi.1.trans hi.2)) zero_le_two)
    linarith only [hp,ht,diagonal_bound G U x hx hu]
  have hs : (Tape.H G x y - Tape.N G x y)/2 = periodicSine L h (x-y) := by
    have hm := reflected_moments G x y
    rw [← hm.1,← hm.2]
    exact sine_formula hh.le y x
  have h2 := mul_nonneg zero_le_two hu
  have ht : (∫ ω, centered G U x ω * centered G U y ω ∂Tape.law G) ≤
      (Tape.overlap G).pair x y - U^2*(Tape.H G x y + Tape.N G x y) + U^4 +
        2*U*(U*periodicSine L h (y-x)) + 2*U*(U*periodicSine L h (x-y)) :=
    (off hh x y he).trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) h2))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) h2))
  rw [← hk,← hs] at ht
  rw [ite_eq_right he,← hk]
  linarith only [hp,ht,overlap_loss (N := Tape.N G x y) hi.2]

omit [Fintype V] [DecidableEq V] in
private theorem vector_injective (hxy : x ≠ y) : Function.Injective ![x,y] := by
  intro a b ha
  fin_cases a <;> fin_cases b
  · rfl
  · exact (hxy ha).elim
  · exact (hxy ha.symm).elim
  · rfl

theorem far (hh : 0 < h) (x y : Cube L) (hxy : x ≠ y) :
    let U := gap (N := 2) NonGaussian.betaChi (project L) 0 1 h
    let m := level (N := 2) NonGaussian.betaChi (project L) 0 h
    let G := rotor L hh.le
    (∫ ω, centered G U x ω * centered G U y ω ∂Tape.law G) +
        Tape.repeated ![x,y] G ≤
      2 * periodicSine L h (y-x)^2 +
        4 * U * periodicMixed L h (y-x) * periodicSine L h (y-x) / m +
        4 * U * periodicMixed L h (x-y) * periodicSine L h (x-y) / m := by
  intro U m G
  have hu : 0 ≤ U := by
    have hp := read_pos (rotor L hh.le) (fun _ => hh) (double x)
    rw [two_moment] at hp
    exact hp.le
  have hx : G.moment x 2 = U := Field.Trail.periodic_moment hh.le x
  have hy : G.moment y 2 = U := Field.Trail.periodic_moment hh.le y
  have hi := interval G x y
  rw [hx,hy] at hi
  have hp : (Tape.overlap G).pair x y + Tape.repeated ![x,y] G ≤
      (Tape.H G x y ^ 2 + Tape.N G x y ^ 2) / 2 :=
    Tape.square_bound ![x,y] G (vector_injective x y hxy)
  have hw := square_loss hi.1 hi.2
  have hk : (Tape.H G x y - Tape.N G x y)/2 = periodicSine L h (y-x) :=
    sine_formula hh.le x y
  rw [hk] at hw
  have h2 := mul_nonneg zero_le_two hu
  have ht : (∫ ω, centered G U x ω * centered G U y ω ∂Tape.law G) ≤
      (Tape.overlap G).pair x y - U^2*(Tape.H G x y + Tape.N G x y) + U^4 +
        2*U*(2*periodicMixed L h (y-x)*periodicSine L h (y-x) / m) +
        2*U*(2*periodicMixed L h (x-y)*periodicSine L h (x-y) / m) :=
    (off hh x y hxy).trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) h2))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) h2))
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht,hp,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
