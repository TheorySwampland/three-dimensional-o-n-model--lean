module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Column
import Mathlib.Tactic

/-! The comparison and shift requirements on a single column are stable
under multiplication by a fixed nonnegative factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable {n : Flow (Side E)} {I : Finset E} {e : E} {ω x y : World N V E m}

variable {rev : Bool} {j : Fin m} {L c : ℝ} {f : Clip.Column m → ℝ}

structure Control (rev : Bool) (j : Fin m) (R L : ℝ) (f : Clip.Column m → ℝ) : Prop where
  meas : Measurable f
  pos : ∀ w, 0 ≤ f w
  compare : ∀ w, Mesh.maximum w () < R → ∀ w', Mesh.maximum w' () < R → f w ≤ 2 * f w'
  shift : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w, Mesh.maximum w () < R →
    Mesh.maximum (Innovation.shift rev j () r w) () < R →
    f (Innovation.shift rev j () r w) ≤ Real.exp (L * |r|) * f w

theorem Control.const (hc : 0 ≤ c) (hL : 0 ≤ L) :
    Control rev j R L (fun _ => c) := by
  refine ⟨measurable_const,fun _ => hc,fun _ _ _ _ => ?_,?_⟩
  · exact le_mul_of_one_le_left hc one_le_two
  exact Eventually.of_forall fun r _ _ _ => le_mul_of_one_le_left hc
    (Real.one_le_exp (mul_nonneg hL (abs_nonneg r)))

theorem Control.mul_const (h : Control rev j R L f) (hc : 0 ≤ c) :
    Control rev j R L (fun w => f w * c) := by
  refine ⟨h.meas.mul measurable_const,fun w => mul_nonneg (h.pos w) hc,
    fun w hw w' hw' => ?_,?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.compare w hw w' hw') hc
  filter_upwards [h.shift] with r hr w hw hw'
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hr w hw hw') hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end
