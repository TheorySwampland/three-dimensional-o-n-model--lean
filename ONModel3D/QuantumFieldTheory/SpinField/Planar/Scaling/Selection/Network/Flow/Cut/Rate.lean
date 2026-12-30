module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric bounds survive the insertion of an initial term and fixed maps at either endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] {r : ℝ}

def delay (x : X) (f : ℕ → X) : ℕ → X
  | 0 => x
  | n+1 => f n

theorem delay_bound {f : ℕ → X} {x : X} {C M : ℝ}
    (hr : 0 < r) (hx : ‖x‖ ≤ M) (hf : ∀ n, ‖f n‖ ≤ C*r^n) (n : ℕ) :
    ‖delay x f n‖ ≤ max M (C/r) * r^n := by
  cases n with
  | zero => rw [delay,pow_zero,mul_one]; exact hx.trans (le_max_left _ _)
  | succ n =>
    rw [delay,pow_succ',← mul_assoc]
    exact (hf n).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hr).mp (le_max_right _ _)) (pow_pos hr _).le)

theorem Decay.delay {f : ℕ → X} (hf : Decay r f) (hr : 0 < r) (x : X) :
    Decay r (Cut.delay x f) := by
  obtain ⟨C,_,hc⟩ := hf
  exact ⟨_,(norm_nonneg _).trans (le_max_left _ _),delay_bound hr le_rfl hc⟩

theorem Decay.sub {f g : ℕ → X} (hf : Decay r f) (hg : Decay r g) :
    Decay r fun n => f n - g n := by
  obtain ⟨C,hc,hf⟩ := hf
  obtain ⟨D,hd,hg⟩ := hg
  exact ⟨C+D,add_nonneg hc hd,fun n => (norm_sub_le _ _).trans
    ((add_le_add (hf n) (hg n)).trans_eq (add_mul _ _ _).symm)⟩

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]

theorem Decay.apply {f : ℕ → X →L[ℝ] Y} (hf : Decay r f) (x : X) :
    Decay r fun n => f n x := by
  obtain ⟨C,hc,hf⟩ := hf
  refine ⟨C*‖x‖,by positivity,fun n => ?_⟩
  exact ((f n).le_of_opNorm_le (hf n) x).trans_eq (by ring)

theorem Decay.pre {f : ℕ → Y →L[ℝ] Z} (hf : Decay r f) (L : X →L[ℝ] Y) :
    Decay r fun n => (f n).comp L := by
  obtain ⟨C,hc,hf⟩ := hf
  refine ⟨C*‖L‖,by positivity,fun n => ?_⟩
  exact ((f n).opNorm_comp_le L).trans ((mul_le_mul_of_nonneg_right (hf n)
    (norm_nonneg _)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
