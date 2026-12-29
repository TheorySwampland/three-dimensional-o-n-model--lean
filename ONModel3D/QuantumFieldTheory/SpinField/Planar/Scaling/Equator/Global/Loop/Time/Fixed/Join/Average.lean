module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Join.Average.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Join.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Payment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Recover.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Average the mixed shoulder and the sector endpoint against the same
opening band. A uniform error on the outer shoulder then controls the
total deviation from the anchored profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Join

open MeasureTheory Real Set Filter StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)

variable {S : Finset Sweep.Site → ℝ} {M p a x s t u R D : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

def averagePrice (p a : ℝ) :=
  6*π*(1/tan (a/2)/p+1) + 2*(3*Mixed.price p+3*Mixed.price p/p+1)

private theorem aperture_pos (hx : exp x ≤ 1/16) (ha : a ∈ Ioc (0:ℝ) (exp x/64)) :
    0 < tan (a/2) :=
  Shoulder.Fillet.tan_half_pos ⟨ha.1,by linarith only [ha.2,hx]⟩

theorem averagePrice_nonneg (hp : p ∈ Ioc (0:ℝ) (1/384)) (hx : exp x ≤ 1/16)
    (ha : a ∈ Ioc (0:ℝ) (exp x/64)) : 0 ≤ averagePrice p a := by
  have hp' := hp.1
  have hk := Mixed.price_pos hp'
  have ht := aperture_pos hx ha
  unfold averagePrice
  positivity

private theorem anchored_measurable (hs : StripEntropy S M) (ha : 0 ≤ a) (x r R : ℝ) :
    Measurable (fun z => Recover.baseline S R r + Quiet.shoulders S (exp x*z) a R r) := by
  have hi := Recover.clip_measurable (r := fun _ : ℝ => r) (f := fun z θ => Quiet.Chord.mixed S r R (exp x*z) θ)
    hs ha measurable_const
    (Quiet.Chord.measurable_mixed S measurable_const measurable_const
      (measurable_fst.const_mul _) measurable_snd)
  have ho := Recover.clip_measurable (r := fun _ : ℝ => r)
    (f := fun z θ => Quiet.Chord.same S r (R+2*r) (exp x*z) θ) hs ha measurable_const
    (Quiet.Chord.measurable_same S measurable_const measurable_const
      (measurable_fst.const_mul _) measurable_snd)
  exact measurable_const.add ((hi.add ho).const_mul _)

private theorem combine_price {B W : ℝ} (hp : 0 < p) (ha : 0 < tan (a/2))
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hD : 0 ≤ D) :
    6*π*((1/tan (a/2)/p)*B + (1/32)*D) +
        2*(3*Mixed.price p*B + (3*Mixed.price p+3*Mixed.price p/p+1)*W) ≤
      averagePrice p a * (B+W+D) := by
  let A := 1/tan (a/2)/p
  let L := 3*Mixed.price p
  let Q := L+L/p+1
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (Mixed.price_pos hp).le
  have hLQ : L ≤ Q := by
    dsimp only [Q]
    linarith only [div_nonneg hL hp.le]
  have h₁ : A*B + (1/32)*D ≤ (A+1)*(B+W+D) := by
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hW,hD]) hA)
      (by linarith only [hB,hW,hD])
  have h₂ : L*B + Q*W ≤ Q*(B+W+D) := by
    rw [mul_add,mul_add]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right hLQ hB) (Q*W)).trans
      (le_add_of_nonneg_right (mul_nonneg (hL.trans hLQ) hD))
  calc
    _ ≤ 6*π*((A+1)*(B+W+D)) + 2*(Q*(B+W+D)) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ zero_le_two)
    _ = _ := by unfold averagePrice; dsimp only [A,Q,L]; ring

theorem average (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (ha : a ∈ Ioc (0:ℝ) (exp x/64)) (ht : s ≤ t) (hu : t ≤ u)
    (hv : u ≤ s+R) (hκ : exp u ≤ 2*exp t) (hD : 0 ≤ D)
    (hV : ∀ z ∈ Icc (1/32:ℝ) (1/16),
      |outerError (entropy ν) (exp t) (exp u+2*exp t) (exp x*z) a| ≤ D) :
    |Recover.read (entropy ν) x a (exp u) (exp t) - profile (entropy ν) p (s,x)/16| ≤
      averagePrice p a * (budget (entropy ν) p x t +
        (∫ v in 0..R, budget (entropy ν) p x (s+v)) + D) := by
  let S := entropy ν
  let r := exp t
  let R' := exp u
  let J := Icc (1/32:ℝ) (1/16)
  let P := profile S p (s,x)
  let K := 2*π*((R'+r)/r)
  let F (z : ℝ) := Recover.baseline S R' r + Quiet.shoulders S (exp x*z) a R' r
  let U (z : ℝ) := inner S r R' (exp x*z) a - single S r (exp x*z) a -
    r*Shoulder.force S r R' (exp x*z)
  let E (z : ℝ) := Radial.endpoint S (exp x*z) t u
  let G (z : ℝ) := 6*π*(|U z|+D) + 2*|E z-P|
  have hK₀ : 0 ≤ K := by dsimp only [K,r,R']; positivity
  have hK₁ : K ≤ 6*π := calc
    K ≤ 2*π*3 := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (exp_pos t)).mpr (by linarith only [hκ])) (by positivity)
    _ = _ := by ring
  have hs := Plane.strip hν
  have hle (z : ℝ) (hz : z ∈ J) : |F z-2*P| ≤ G z := by
    have he : F z-2*E z = K*(U z+outerError S r (R'+2*r) (exp x*z) a) := by
      simpa only [F,E,K,U,outerError,r,R',log_exp] using disk hs (exp_pos t) (exp_pos u) (exp x*z) a
    calc
      |F z-2*P| = |K*(U z+outerError S r (R'+2*r) (exp x*z) a)+2*(E z-P)| := by
        rw [← he]
        congr 1
        ring
      _ ≤ K*(|U z|+|outerError S r (R'+2*r) (exp x*z) a|)+2*|E z-P| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul K,abs_mul (2:ℝ),abs_of_nonneg hK₀,abs_of_pos (show (0:ℝ) < 2 from two_pos)]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) hK₀) _
      _ ≤ G z := add_le_add_left (mul_le_mul hK₁ (add_le_add_right (hV z hz) |U z|)
        (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)) _
  obtain ⟨hiU,hU⟩ := Mixed.payment hν hp hx ha hu
  have hiU' : IntegrableOn (fun z => |U z|) J := hiU
  have hiE : IntegrableOn (fun z => |E z-P|) J := Mixed.shifted_integrable hν hp hx hu s
  have hiD : IntegrableOn (fun _ : ℝ => D) J := integrable_const _
  have hiA : IntegrableOn (fun z => |U z|+D) J := hiU'.add hiD
  have hiG : IntegrableOn G J := (hiA.const_mul (6*π)).add (hiE.const_mul 2)
  have hG : (∫ z in J, G z) =
      6*π*((∫ z in J, |U z|)+(1/32)*D)+2*(∫ z in J, |E z-P|) := by
    unfold G
    rw [integral_add (hiA.const_mul (6*π)) (hiE.const_mul 2),
      integral_const_mul,integral_const_mul,integral_add hiU' hiD,Mixed.width]
  have hm : Measurable F := anchored_measurable hs ha.1.le x r R'
  have hi : IntegrableOn (fun z => F z-2*P) J := by
    refine hiG.mono' (hm.sub_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Icc)] with z hz
    rw [Real.norm_eq_abs]
    exact hle z hz
  have hiP : IntegrableOn (fun _ : ℝ => 2*P) J := integrable_const _
  have hiF : IntegrableOn F J := (hi.add hiP).congr (.of_forall fun z => sub_add_cancel ..)
  have hread : Recover.read S x a R' r - P/16 = ∫ z in J, F z-2*P := by
    rw [integral_sub hiF hiP,Mixed.width]
    change (∫ z in J, F z) - P/16 = (∫ z in J, F z) - (1/32)*(2*P)
    ring
  have hB : 0 ≤ budget S p x t := zero_le_one.trans (budget_one hν hp.1 hx t)
  have hW : 0 ≤ ∫ v in 0..R, budget S p x (s+v) :=
    intervalIntegral.integral_nonneg (by linarith only [ht,hu,hv])
      (fun v _ => zero_le_one.trans (budget_one hν hp.1 hx _))
  rw [show Recover.read (entropy ν) x a (exp u) (exp t) - profile (entropy ν) p (s,x)/16 =
    ∫ z in J, F z-2*P from hread,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hiG ?_).trans ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Icc)] with z hz
    rw [Real.norm_eq_abs]
    exact hle z hz
  rw [hG]
  have hU' : (∫ z in J, |U z|) ≤ (1/tan (a/2)/p)*budget S p x t := hU
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add_left hU' ((1/32:ℝ)*D)) (by positivity))
    (mul_le_mul_of_nonneg_left (Mixed.anchored hν hp hx ht hu hv) zero_le_two)).trans ?_
  exact combine_price hp.1 (aperture_pos hx ha) hB hW hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Join
end
