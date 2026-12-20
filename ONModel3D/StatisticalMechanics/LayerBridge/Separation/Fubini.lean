module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Kernel

/-! The joint density from a pair of endpoints and the conditional middle
layer, os/vector/bridge.md, lines 97–105. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory Prism

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X) (r : ℕ) (p : C(X × X, ℝ)) (c : ℝ)

def joint : C(X × X × X, ℝ) :=
  ⟨fun w => c * p (w.1, w.2.2) * bridge A r w,
    (continuous_const.mul (p.continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).mul
        (bridge A r).continuous⟩

theorem joint_apply (x y z : X) :
    joint A r p c (x, y, z) = c * p (x, z) * bridge A r (x, y, z) := rfl

theorem integral_joint (f g l : C(X, ℝ)) :
    (∫ x, ∫ y, ∫ z, f x * g y * l z * joint A r p c (x, y, z) ∂A.ρ ∂A.ρ ∂A.ρ) =
      c * ∫ x, ∫ z, f x * l z * center A r g (x, z) * p (x, z) ∂A.ρ ∂A.ρ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hc : Continuous (fun w : X × X => f x * g w.1 * l w.2 * joint A r p c (x, w)) :=
    ((continuous_const.mul (g.continuous.comp continuous_fst)).mul
      (l.continuous.comp continuous_snd)).mul
        ((joint A r p c).continuous.comp (continuous_const.prodMk continuous_id))
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [center_apply, ← integral_const_mul, ← integral_mul_const, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [joint_apply]
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
