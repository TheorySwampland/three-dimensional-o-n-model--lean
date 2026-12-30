module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Move on the affine line through a constant law and the initial
reader. The allowed radius only uses the original positive floor,
the center and the neighborhood size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval

open Reference MeasureTheory Critical
open Selection.Letter.Packet.Field
open UniqueCFT.Report (Law)

variable {A : Type} [Fintype A] {P Q T : Reader A} {p : Law A} {s₀ s t κ δ : ℝ}

def radius (s₀ κ δ : ℝ) := min (s₀/2) (min ((κ/2)*s₀) ((δ/4)*s₀))

theorem radius_pos (hs₀ : 0 < s₀) (hκ : 0 < κ) (hδ : 0 < δ) : 0 < radius s₀ κ δ :=
  lt_min (half_pos hs₀) (lt_min (mul_pos (half_pos hκ) hs₀)
    (mul_pos (div_pos hδ (by norm_num)) hs₀))

def rowMass (T : Reader A) (p : Law A) (s₀ s : ℝ) (ω : Field 2) (b : A) :=
  p.mass b + s/s₀ * ((T.law ω).mass b - p.mass b)

theorem rowMass_center (hs₀ : 0 < s₀) (T : Reader A) (p : Law A) (ω : Field 2) (b : A) :
    rowMass T p s₀ s₀ ω b = (T.law ω).mass b := by
  rw [rowMass,div_self hs₀.ne',one_mul,add_comm,sub_add_cancel]

theorem rowMass_difference (hs₀ : 0 < s₀) (T : Reader A) (p : Law A) (s t : ℝ)
    (ω : Field 2) (b : A) :
    |rowMass T p s₀ s ω b - rowMass T p s₀ t ω b| =
      |s-t|/s₀ * |(T.law ω).mass b - p.mass b| := by
  rw [rowMass,rowMass,add_sub_add_left_eq_sub,← sub_mul,← sub_div,abs_mul,abs_div,abs_of_pos hs₀]

theorem rowMass_floor (hs₀ : 0 < s₀) (hb : ∀ ω b, κ ≤ (T.law ω).mass b)
    (p : Law A) (hs : |s-s₀| ≤ radius s₀ κ δ) (ω : Field 2) (b : A) :
    κ/2 ≤ rowMass T p s₀ s ω b := by
  have hu : |(T.law ω).mass b - p.mass b| ≤ 1 := abs_le.mpr
    ⟨by linarith [(T.law ω).positive b,p.le_one b],
      by linarith [p.positive b,(T.law ω).le_one b]⟩
  have hv : |s-s₀| / s₀ ≤ κ/2 := (div_le_iff₀ hs₀).mpr
    (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hl := (rowMass_difference hs₀ T p s s₀ ω b).trans_le
    ((mul_le_mul_of_nonneg_left hu (div_nonneg (abs_nonneg _) hs₀.le)).trans
      ((mul_one _).trans_le hv))
  rw [rowMass_center hs₀] at hl
  linarith [(abs_le.mp hl).1,hb ω b]

def Affine (T : Reader A) (p : Law A) (s₀ s : ℝ) (P : Reader A) : Prop :=
  ∀ ω b, (P.law ω).mass b = rowMass T p s₀ s ω b

theorem affine (hs₀ : 0 < s₀) (hκ : 0 < κ) (hb : ∀ ω b, κ ≤ (T.law ω).mass b)
    (p : Law A) (hs : |s-s₀| ≤ radius s₀ κ δ) : ∃ P, Affine T p s₀ s P := by
  let R (ω : Field 2) : Law A := {
    mass := rowMass T p s₀ s ω
    positive := fun b => (half_pos hκ).trans_le (rowMass_floor hs₀ hb p hs ω b)
    total := by
      simp only [rowMass,Finset.sum_add_distrib,← Finset.mul_sum,
        Finset.sum_sub_distrib,Law.total,sub_self,mul_zero,add_zero] }
  have hm (b : A) : Measurable fun ω => (R ω).mass b :=
    measurable_const.add (measurable_const.mul ((T.measurable b).sub measurable_const))
  exact ⟨⟨R,hm⟩,fun _ _ => rfl⟩

theorem reader_ext (h : ∀ ω b, (P.law ω).mass b = (Q.law ω).mass b) : P = Q := by
  have he : P.law = Q.law := funext fun ω => Law.ext (funext (h ω))
  cases P
  cases Q
  cases he
  rfl

theorem Affine.center (h : Affine T p s₀ s₀ P) (hs₀ : 0 < s₀) : P = T :=
  reader_ext fun ω b => (h ω b).trans (rowMass_center hs₀ T p ω b)

theorem Affine.variation (h : Affine T p s₀ s P) (h' : Affine T p s₀ t Q)
    (hs₀ : 0 < s₀) (ω : Field 2) :
    Variation (signed P Q) ω ≤ |s-t| / s₀ * 2 := by
  refine le_trans (b := |s-t| / s₀ * ∑ b, |(T.law ω).mass b - p.mass b|) ?_
    (mul_le_mul_of_nonneg_left (discrepancy _ _) (div_nonneg (abs_nonneg _) hs₀.le))
  rw [Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
  rw [signed,h,h',rowMass_difference hs₀]

theorem Affine.bound (h : Affine T p s₀ s P) (h' : Affine T p s₀ t Q)
    (hs₀ : 0 < s₀) (μ : FieldLaw 2) :
    distance μ P Q ≤ 2/s₀ * |s-t| := by
  refine (distance_le μ (mul_nonneg (div_nonneg (abs_nonneg _) hs₀.le) zero_le_two)
    (h.variation h' hs₀)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval
end
