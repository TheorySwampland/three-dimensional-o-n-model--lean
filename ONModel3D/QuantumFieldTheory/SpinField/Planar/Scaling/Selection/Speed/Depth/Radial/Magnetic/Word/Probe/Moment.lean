module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Jensen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Weight

/-! Estimate full truncated norms using the individual coefficient bounds. The prefactor is independent of the number of observed outcomes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe

open Finset WordJet PowerSeries
open scoped Classical

variable {Ω I : Type} [Fintype Ω] [Fintype I]
    {q : Ω → ℝ} {v g : I → ℝ} {F : Ω → I → ℝ} {a : Ω → ℝ}
    {d k : ℕ} {M : ℝ}

theorem push (hq : ∀ x, 0 ≤ q x) (hf : ∀ x i, 0 ≤ F x i) (hu : ∀ x, ∑ i, F x i = 1)
    (hb : ∀ i, ∑ x, q x * F x i = v i)
    (hg : ∀ i, ∑ x, q x * F x i * a x = v i * g i) (d : ℕ) :
    ∑ i, v i * |g i|^d ≤ ∑ x, q x * |a x|^d := by
  refine (sum_le_sum fun i _ =>
    average (fun x => mul_nonneg (hq x) (hf x i)) (hb i) (hg i) d).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← sum_mul,← mul_sum,hu,mul_one]

theorem moment (hq : ∀ i, 0 ≤ v i) (hv : ∑ i, v i ≤ M) (f : I → Direction)
    (he : ∀ j ≤ k, ∑ i, v i * |coeff j (f i)|^d ≤ M) :
    ∑ i, v i * (1 + testNorm k 1 (f i))^d ≤ (k+2:ℝ)^(d+1) * M := by
  let Y (i : I) (j : Option ℕ) := j.elim 1 fun n => |coeff n (f i)|
  have hy (i : I) (j : Option ℕ) : 0 ≤ Y i j := by cases j <;> simp [Y]
  have hh : ∀ j ∈ (range (k+1)).insertNone, ∑ i, v i * Y i j ^ d ≤ M := by
    rw [forall_mem_insertNone]
    exact ⟨by simpa [Y] using hv,fun j hj => he _ (mem_range_succ_iff.mp hj)⟩
  have ht := sum_moment (fun i _ => hq i) insertNone_nonempty Y (fun i _ j _ => hy i j) hh
  simp only [sum_insertNone,card_insertNone,card_range,Y,Option.elim_none,Option.elim_some] at ht
  rw [show ((k+1+1:ℕ):ℝ) = (k+2:ℝ) by push_cast; ring] at ht
  simpa only [Screen.norm_sum] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe
end
