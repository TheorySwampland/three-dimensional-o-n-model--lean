module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Near

/-! The remainders of the physical elimination contract. Lifting an approximate feedback solution converts it to an approximate orbit in the radial Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


variable {H K W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K}
    {e : W →L[ℝ] H} {q : ℝ} {p : ℕ}

open Network.Flow.Channel (rest coefficient)

local notation "R" => rest t f g D
local notation "B" => t.comp (f.comp D)


structure Lifted (t : H →L[ℝ] H) (f : K →L[ℝ] H) (g : H →L[ℝ] K) (D : K →L[ℝ] K)
    (y : ℕ → K) (z : ℕ → H) : Prop where
  step : ∀ n, z (n+1) = rest t f g D (z n) + t (f (D (y n)))
  reads : Near (fun n => g (z n)) y

namespace Lifted

variable {y : ℕ → K} {z : ℕ → H} (h : Lifted t f g D y z)
include h

theorem shift (p : ℕ) : Lifted t f g D (delta p y) (delta p z) := by
  refine ⟨fun n => ?_,?_⟩
  · simp only [delta,show n+1+p = n+p+1 by omega,h.step,map_sub]
    abel
  simp only [delta,map_sub]
  exact h.reads.delta p

theorem follows : Near (fun n => z (n+1)) (fun n => t (z n)) := by
  have hh := h.reads.symm.map B
  refine (show Tendsto _ _ _ from hh).congr fun n => ?_
  change t (f (D (y n))) - t (f (D (g (z n)))) = z (n+1) - t (z n)
  have he : R (z n) = t (z n) - t (f (D (g (z n)))) := map_sub t _ _
  rw [h.step,he]
  abel

theorem lag (hp : ∀ n, y (n+p) = y n) (n k : ℕ) :
    delta p z (n+k) = (R^k) (delta p z n) := by
  induction k with
  | zero => rw [pow_zero,add_zero]; rfl
  | succ k ih =>
    rw [← add_assoc,(h.shift p).step,ih,show delta p y (n+k) = 0 from sub_eq_zero.mpr (hp _),
      map_zero,map_zero,map_zero,add_zero,pow_succ']
    rfl

theorem small_lag (hc : Channel t f g D e q) (hp : ∀ n, y (n+p) = y n) :
    Tendsto (delta p z) atTop (𝓝 0) := by
  have h₀ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.nonneg hc.small).mul_const
    ‖(1 : H →L[ℝ] H)‖).mul_const ‖delta p z 0‖
  rw [zero_mul,zero_mul] at h₀
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h₀)
  have he := h.lag hp 0 n
  rw [zero_add] at he
  rw [he]
  exact ((R^n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hc.power_bound n) (norm_nonneg _))

end Lifted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
