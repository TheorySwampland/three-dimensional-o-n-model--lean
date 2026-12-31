module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop

/-! Use a fixed subdivision for every term of a given joint degree. The unused part is removed when reading the final graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open MeasureTheory
open Support (Carrier Fiber Space point)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (price price_pos)

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X Y : Finset Site}
    {η θ : Wide}


def width (h : η.val < θ.val) (n k : ℕ) : Wide :=
  ⟨max η.val (θ.val - k * ((θ.val-η.val)/n)),
    η.nonneg.trans (le_max_left _ _),
    max_le η.le_one ((sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (sub_nonneg.mpr h.le) (Nat.cast_nonneg _)))).trans θ.le_one)⟩

theorem width_lower (h : η.val < θ.val) (n k : ℕ) : η.val ≤ (width h n k).val :=
  le_max_left _ _

theorem width_upper (h : η.val < θ.val) (n k : ℕ) : (width h n k).val ≤ θ.val :=
  max_le h.le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (div_nonneg
    (sub_nonneg.mpr h.le) (Nat.cast_nonneg _))))

theorem width_zero (h : η.val < θ.val) (n : ℕ) : width h n 0 = θ := by
  apply Subtype.ext
  change max η.val (θ.val - (↑(0:ℕ):ℝ) * ((θ.val-η.val)/n)) = θ.val
  rw [Nat.cast_zero,zero_mul,sub_zero,max_eq_right h.le]

theorem width_val (h : η.val < θ.val) (hn : 0 < n) (hk : k ≤ n) :
    (width h n k).val = θ.val - k * ((θ.val-η.val)/n) := by
  refine max_eq_right (le_sub_comm.mpr ?_)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (div_nonneg
    (sub_nonneg.mpr h.le) (Nat.cast_nonneg _))).trans_eq
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'))

theorem width_step (h : η.val < θ.val) (hk : k < n) :
    (width h n (k+1)).val = (width h n k).val - (θ.val-η.val)/n := by
  rw [width_val h (by omega) (show k+1 ≤ n from hk),width_val h (by omega) hk.le,Nat.cast_add,Nat.cast_one]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
