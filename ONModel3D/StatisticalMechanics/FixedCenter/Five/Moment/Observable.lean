module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Monotone
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Exterior
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Ball

/-! Readings on the two sides of the radius cutoff. Multiplication by the
conditional mass converts them to the unnormalized quantities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Set Split MeasureTheory LeeYang PhaseDiagram
open Moderate.Coupling (Distinct both)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {d : V → ℝ}

def above (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (i : V) (l r : ℝ) :=
  if r ≤ d i then d i ^ (-l-1) * shift u v J s d i else 0

def below (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (i : V) (r : ℝ) :=
  if d i < r then 1 + visitAvg u v J s d i / d i else 0

def belowMass (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (i : V) (r : ℝ) :=
  (if d i < r then mass d (plus u v J s d) else 0) + low r (d i) * visitMass u v J s d i

variable (h : Network u v J D) (s : E → ℝ)
include h

theorem mass_above (hd : Box d) (i : V) (l r : ℝ) :
    mass d (plus u v J s d) * above u v J s d i l r =
      high l r (d i) * imbalance u v J s d i := by
  unfold above high
  split
  · rw [mul_left_comm, mass_shift u v h.strength s hd i, ← mul_assoc, Real.rpow_sub_one (hd.pos i).ne',
      div_mul_cancel₀ _ (hd.pos i).ne']
  · rw [zero_mul, mul_zero]

theorem mass_below (hd : Box d) (i : V) (r : ℝ) :
    mass d (plus u v J s d) * below u v J s d i r = belowMass u v J s d i r := by
  unfold below belowMass low
  split
  · rw [mul_add, mul_one, ← mul_div_assoc, mass_visit h s hd i, div_eq_inv_mul]
  · rw [mul_zero, zero_mul, add_zero]

theorem belowMass_nonneg (hd : Box d) (i : V) (r : ℝ) :
    0 ≤ belowMass u v J s d i r := by
  unfold belowMass
  refine add_nonneg ?_ (mul_nonneg (low_nonneg _ (hd.pos i).le)
    (visitMass_nonneg h s (box_mem hd) i))
  split
  · exact (mass_pos h.strength u v s d).le
  · exact le_rfl

theorem belowMass_le (hd : Box d) (i : V) (r : ℝ) :
    belowMass u v J s d i r ≤ low r (d i) * visitWeight u v J s d i := by
  rw [belowMass, visitWeight, mul_add]
  refine add_le_add_left ?_ _
  unfold low
  split
  · exact le_mul_of_one_le_left (mass_pos h.strength u v s d).le
      ((one_le_inv₀ (hd.pos i)).mpr (hd.small i))
  · rw [zero_mul]

theorem tailAvg_nonneg (hd : Box d) (i : V) (K : ℝ) : 0 ≤ tailAvg u v J s d i K := by
  refine nonneg_of_mul_nonneg_right ?_ (mass_pos h.strength u v s d)
  rw [mass_tail h s hd i K]
  exact tailMass_nonneg h s (box_mem hd) i K

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
