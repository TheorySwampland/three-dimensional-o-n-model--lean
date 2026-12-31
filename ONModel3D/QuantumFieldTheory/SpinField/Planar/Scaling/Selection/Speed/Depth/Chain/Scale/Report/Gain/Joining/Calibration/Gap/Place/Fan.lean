module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Bands
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Margin

/-! The distinguished slot changes radius along the sweep. All other
slots keep their original centers and compression scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Report (tile Grading)

variable {κ : Type} {F : Frame κ} {m M N n a c : ℕ} {u : ℝ}

structure Fan (F : Frame κ) (m M N n : ℕ) (u : ℝ) where
  b : Bands F m M N u
  grading : Grading F m
  positive : 1/3 ≤ u
  small : u < 1/2
  k : Fin n
  x : Fin n → Point 2
  depth : Fin n → ℕ
  separation : ∀ i j, i ≠ j → (tile F m (depth i)).val ≤ ‖x i-x j‖
  edge : ∀ i, ‖x i‖ + (tile F m (depth i)).val*u ≤ u
  root_edge : ‖x k‖ + (tile F m M).val*u ≤ u

namespace Fan

variable (Y : Fan F m M N n u)

def origin (j : ℕ) : Point 2 := if j = N then 0 else Y.x Y.k
def level (a : ℕ) (i : Fin n) := if i = Y.k then a else Y.depth i
def bin (i : Fin n) := Y.b.index ‖Y.x i-Y.x Y.k‖

include Y in
theorem pos : 0 < u := lt_of_lt_of_le (by norm_num) Y.positive

theorem root_inside {s : Finset (Fin n)} (hs : Span Y.bin M N a c s) :
    ‖Y.x Y.k - Y.origin c‖ + (tile F m a).val*u ≤ (tile F m c).val*u ∨ a = N := by
  rcases hs.start with ha|ha
  · left
    by_cases he : c = N
    · rw [origin,ite_eq_left he,sub_zero,he,Y.b.full,one_mul]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Y.b.mono ha) Y.pos.le)).trans
        Y.root_edge
    rw [origin,ite_eq_right he,sub_self,norm_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (Y.b.mono hs.mono) Y.pos.le
  exact .inr ha

variable {s : Finset (Fin n)} (hs : Span Y.bin M N a c s) (hk : Y.k ∉ s)

include hs hk

theorem inner (i : Fin n) (hi : i ∈ s) :
    ‖Y.x i - Y.origin c‖ + (tile F m (Y.depth i)).val*u ≤ (tile F m c).val*u := by
  by_cases he : c = N
  · rw [origin,ite_eq_left he,sub_zero,he,Y.b.full,one_mul]
    exact Y.edge i
  rw [origin,ite_eq_right he]
  have hx := Y.separation i Y.k (fun h => hk (h ▸ hi))
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hx Y.pos.le)).trans
    (Y.b.inside (hs.stop.resolve_right he) ((hs.upper i hi).resolve_right he)
      (norm_nonneg _) Y.pos.le)

theorem contained (ha : a ≤ M) (i : Fin n) (hi : i ∈ insert Y.k s) :
    ‖Y.x i - Y.origin c‖ + (tile F m (Y.level a i)).val*u ≤ (tile F m c).val*u := by
  rcases mem_insert.mp hi with he|hi
  · subst i
    rw [level,ite_eq_left rfl]
    exact (Y.root_inside hs).resolve_right (ne_of_lt (ha.trans_lt Y.b.terminal))
  rw [level,ite_eq_right (show i ≠ Y.k from fun h => hk (h ▸ hi))]
  exact Y.inner hs hk i hi

theorem fitted (ha : a ≤ M) (i : Fin n) (hi : i ∈ insert Y.k s) :
    (tile F m (Y.level a i)).val ≤ (tile F m c).val :=
  le_of_mul_le_mul_right ((le_add_of_nonneg_left (norm_nonneg _)).trans
    (Y.contained hs hk ha i hi)) Y.pos

omit hk in
theorem reach (i j : Fin n) (hj : j ∈ insert Y.k s) (hij : i ≠ j) :
    (tile F m (Y.level a i)).val ≤ ‖Y.x i - Y.x j‖ := by
  by_cases he : i = Y.k
  · subst i
    rw [level,ite_eq_left rfl,norm_sub_rev]
    have hx := Y.separation j Y.k hij.symm
    exact Y.b.outer (hs.lower j ((mem_insert.mp hj).resolve_left hij.symm))
      ((Y.b.mono (Nat.zero_le _)).trans hx)
  rw [level,ite_eq_right he]
  exact Y.separation _ _ hij

omit hk in
theorem apart (i j : Fin n) (hi : i ∈ insert Y.k s) (hj : j ∈ insert Y.k s)
    (hij : i ≠ j) :
    (tile F m (Y.level a i)).val*u + (tile F m (Y.level a j)).val*u ≤ ‖Y.x i-Y.x j‖ := by
  have h₁ := Y.reach hs i j hj hij
  have h₂ := Y.reach hs j i hi hij.symm
  rw [norm_sub_rev] at h₂
  exact (add_le_add (mul_le_mul_of_nonneg_right h₁ Y.pos.le)
    (mul_le_mul_of_nonneg_right h₂ Y.pos.le)).trans (by
      nlinarith only [Y.small,norm_nonneg (Y.x i-Y.x j)])

end Fan
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
