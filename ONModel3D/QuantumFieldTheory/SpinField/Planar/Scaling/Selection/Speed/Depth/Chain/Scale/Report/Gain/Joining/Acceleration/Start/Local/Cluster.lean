module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Gap

/-! Use one temporary centre at the innermost scale. All other new labels have bounded cost there, independently of the length of the new arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

open Critical (Spacing)
variable {v : Flow.Family} {y : Point 2} {a : Spacing} {ε : ℝ}

theorem erase_anchor (w v : Flow.Family) (y : Point 2) (a : Spacing) :
    gaps (Flow.join w v).2 2 ≤ gaps (Flow.join (Flow.join w (anchor y a)) v).2 2 := by
  refine omega_dom (z := centers (Flow.join w v)) (s := radii (Flow.join w v))
    (z' := centers (Flow.join (Flow.join w (anchor y a)) v)) ?_ (radii_pos _) (radii_pos _) 2
  intro j
  cases j using Fin.addCases with
  | left j =>
    refine ⟨(j.castAdd (anchor y a).1).castAdd v.1,?_⟩
    simp only [centers,radii,Flow.join,Fin.append_left,le_refl,and_self]
  | right j =>
    refine ⟨j.natAdd (Flow.join w (anchor y a)).1,?_⟩
    simp only [centers,radii,Flow.join,Fin.append_right,le_refl,and_self]

theorem cluster (hb : b ≤ 2) (ha : a.val ≤ cap b w (center y))
    (hε : 0 < ε) (hε' : ε ≤ 1) (hc : ∀ j, radius (centers v j - y) ≤ a.val)
    (hs : ∀ j, ε*a.val ≤ radii v j) :
    gaps (Flow.join w v).2 2 ≤ gaps w.2 2 +
      unitVolume * (Real.log (2/b) + Real.log (cap b w (center y) / a.val) + 3) +
        (v.1:ℝ) * (unitVolume * (Real.log ε⁻¹ + 3)) := by
  let i := (⟨0,by exact Nat.zero_lt_one⟩ : Fin (anchor y a).1).natAdd w.1
  have hh : centers (Flow.join w (anchor y a)) i = y := by
    simp only [centers,Flow.join,i,Fin.append_right]
    rfl
  have hr : radii (Flow.join w (anchor y a)) i = a.val := by
    simp only [radii,Flow.join,i,Fin.append_right]
    rfl
  refine (erase_anchor w v y a).trans ((append i (v := v)
    (fun j => by rw [hh]; exact hc j) hr.le (mul_pos hε a.property)
    hs (mul_le_of_le_one_left a.property.le hε')
      (ha.trans ((cap_le ..).trans hb))).trans ?_)
  rw [show a.val / (ε*a.val) = ε⁻¹ by have hp : 0 < a.val := a.property; field_simp]
  exact add_le_add_left (anchor_gap hb ha) _

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
