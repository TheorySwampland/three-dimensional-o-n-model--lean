module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Delay
import Mathlib.Tactic.Positivity

/-! Every charge for restoring the distant conditional mean contains a rapidly decreasing factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Scale

open Filter Real Meet
variable {l : Filter ℕ} {a F G : ℕ → ℝ} {c d D B : ℝ} {k N m M : ℕ}

variable {R : ℕ → ℕ}

theorem base (ha : PositiveScale l a) (hR : Bounded l a (fun s => (R s:ℝ)))
    (hF : Bounded l a F) (k : ℕ) : Bounded l a (fun s => Energy.base k (R s) (F s)) := by
  have h₁ := constant ha zero_le_one
  exact (constant ha (by positivity : (0:ℝ) ≤ k+1)).mul ((hR.add h₁ ha).mul
    ((((constant ha zero_le_two).mul hR).add h₁ ha).pow 3 |>.mul hF))

theorem cost (ha : PositiveScale l a) (h : Bounded l a F) (k : ℕ) :
    Bounded l a (fun s => Marginal.Correction.cost k (F s)) :=
  (constant ha (by positivity : (0:ℝ) ≤ k+1)).mul
    (((constant ha zero_le_one).add h ha).pow (k+1))

theorem reciprocal (ha : PositiveScale l a) (h : Bounded l a F) (k : ℕ) :
    Bounded l a (fun s => Marginal.Correction.reciprocal k (F s)) :=
  (constant ha (by positivity : (0:ℝ) ≤ 2^k*2)).mul
    (((constant ha zero_le_one).add h ha).pow (k+1))

theorem loss (ha : PositiveScale l a) (h : Rapid l a F) (k : ℕ) :
    Rapid l a (fun s => Marginal.Correction.loss k (F s)) :=
  (constant ha (Nat.cast_nonneg k)).times
    ((((constant ha zero_le_one).add h.bounded ha).pow (k+1)).times
      ((constant ha zero_le_two).times h))

theorem tariff (ha : PositiveScale l a) (hR : Bounded l a (fun s => (R s:ℝ)))
    (hF : Bounded l a F) (k : ℕ) :
    Bounded l a (fun s => Shift.tariff k (R s) (F s)) := by
  have ht := cost ha (base ha hR hF k) k
  exact (ht.mul (constant ha zero_le_one)).mul (reciprocal ha ht k)

theorem drift (ha : PositiveScale l a) (hB : 0 ≤ B) (hc : 0 < c) (hm : 1 ≤ m)
    (hF : Bounded l a F) (k : ℕ) :
    Rapid l a (fun s => Shift.drift (radius a m s) k B c (F s)) :=
  (constant ha (by positivity : (0:ℝ) ≤ k+1)).times
    (((constant ha (Exterior.charge_pos hB).le).mul (hF.pow 2)).times
      (rapid_radius ha hm (by positivity : 0 < c/32)))

theorem delay (ha : PositiveScale l a) (hB : 0 ≤ B) (hc : 0 < c) (hd : 0 < d) (hm : 1 ≤ m)
    (hR : Bounded l a (fun s => (R s:ℝ))) (hF : Bounded l a F) (k : ℕ) :
    Rapid l a (fun s => Shift.delay k (radius a m s) (R s) d (F s) c B) := by
  have hb := base ha hR hF k
  have hq := cost ha hb k
  have hr := hq.times (loss ha (hb.times (rapid_radius ha hm
    (by positivity : 0 < d/4))) k)
  have he := drift ha hB hc hm hq k
  have hA := tariff ha hR hF k
  have h₁ := hr.mul ((constant ha zero_le_one).add hA ha)
  have h₂ := (he.add (he.mul hA) ha).mul (cost ha (hb.add hb ha) k)
  exact (h₁.add h₂ ha).mul (reciprocal ha hq k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Scale
end
