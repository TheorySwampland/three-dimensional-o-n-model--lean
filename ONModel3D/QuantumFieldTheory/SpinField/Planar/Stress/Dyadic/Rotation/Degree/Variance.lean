module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Cost

/-! # One step of the mixed difference estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

/-- Positive on nodes whose mixed difference is small and whose descendants
are not all covered by exceptional squares. -/
def score (m b : Field) (z : Node) := max 0 (1 - 196 * (m z)^2 - b z)

def variance (d : Node) (f : Field) (z : Node) := (diff d f z)^2 / 4

theorem score_nonneg (m b : Field) (z : Node) : 0 ≤ score m b z := le_max_left _ _

theorem variance_mix (d e : Node) (f : Field) (z : Node) :
    variance d (mix e f) z ≤ mix e (variance d f) z := by
  simp only [variance, diff_mix, mix]
  nlinarith only [sq_nonneg (diff d f z - diff d f (z+e))]

theorem score_mix (d : Node) (m b : Field) (z : Node) :
    score (mix d m) (mix d b) z ≤ mix d (score m b) z + 196 * variance d m z := by
  refine max_le (add_nonneg (mix_nonneg (score_nonneg m b) d z)
    (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (by norm_num)))) ?_
  have h (w : Node) : 1 - 196 * (m w)^2 - b w ≤ score m b w := le_max_right _ _
  unfold mix variance diff
  linarith only [h z, h (z+d)]

theorem score_two (d : Node) (m b : Field) (z : Node) :
    score (mix d (mix d m)) (mix d (mix d b)) z ≤
      mix d (mix d (score m b)) z + 392 * mix d (variance d m) z := by
  refine (score_mix d _ _ z).trans ?_
  have h := variance_mix d d m z
  have h₁ := score_mix d m b z
  have h₂ := score_mix d m b (z+d)
  simp only [mix] at h h₁ h₂ ⊢
  linarith only [h, h₁, h₂]

theorem score_blend (d e : Node) (m b : Field) (z : Node) :
    score (blend d e m) (blend d e b) z ≤
      blend d e (score m b) z + 392 *
        (mix d (mix e (mix e (variance d m))) z +
          mix d (mix d (mix e (variance e m))) z) := by
  refine (score_two d (mix e (mix e m)) (mix e (mix e b)) z).trans ?_
  have h₁ := mix_mono (mix_mono (score_two e m b) d) d z
  have h₂ := mix_mono (fun w => (variance_mix d e (mix e m) w).trans
    (mix_mono (variance_mix d e m) e w)) d z
  unfold blend
  rw [show mix d (mix d (fun w => mix e (mix e (score m b)) w +
      392 * mix e (variance e m) w)) z =
      mix d (mix d (mix e (mix e (score m b)))) z +
      392 * mix d (mix d (mix e (variance e m))) z by unfold mix; ring] at h₁
  linarith only [h₁, h₂]

theorem mix_congr {d z : Node} {f g : Field}
    (h : f z = g z) (h' : f (z+d) = g (z+d)) : mix d f z = mix d g z := by
  rw [mix, mix, h, h']

theorem variance_eq_gap {d e : Node} {m a : Field} (ha : diff d m = diff e a)
    (z : Node) (h : |a z| ≤ 1) (h' : |a (z+e)| ≤ 1) :
    variance d m z = gap e a z := by
  rw [variance, ha, gap_eq h h']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
