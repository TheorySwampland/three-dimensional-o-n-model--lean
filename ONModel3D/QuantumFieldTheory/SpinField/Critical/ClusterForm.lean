module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WordControl
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cross

/-! A single pair of blocks and a fixed displacement. The finite-lattice
complex covariance tends to exactly the difference in the joint cluster
axiom, and the two second moments have translation-independent limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (clusterTensor clusterTensor_apply
  translateTest translateTest_apply)
open scoped Topology

variable {N : ℕ+} {n m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}

def clusterGap (M : MomentFamily N) (l : Fin n → Fin N) (q : Fin m → Fin N)
    (f : Test 2 n) (g : Test 2 m) (v : Point 2) : ℂ :=
  M (n+m) (Fin.append l q) (clusterTensor f g v) - M n l f * M m q g

theorem clusterGap_sub_left (M : MomentFamily N) (l : Fin n → Fin N) (q : Fin m → Fin N)
    (f u : Test 2 n) (g : Test 2 m) (v : Point 2) :
    clusterGap M l q (f - u) g v = clusterGap M l q f g v - clusterGap M l q u g v := by
  have he : clusterTensor (f-u) g v = clusterTensor f g v - clusterTensor u g v := by
    ext
    simp [sub_mul]
  rw [clusterGap,clusterGap,clusterGap,he,map_sub,map_sub,sub_mul]
  ring

theorem clusterGap_sub_right (M : MomentFamily N) (l : Fin n → Fin N) (q : Fin m → Fin N)
    (f : Test 2 n) (g u : Test 2 m) (v : Point 2) :
    clusterGap M l q f (g - u) v = clusterGap M l q f g v - clusterGap M l q f u v := by
  have he : clusterTensor f (g-u) v = clusterTensor f g v - clusterTensor f u v := by
    ext
    simp [mul_sub]
  rw [clusterGap,clusterGap,clusterGap,he,map_sub,map_sub,mul_sub]
  ring

theorem cross_word (ν : ProbabilityMeasure (SpinConfiguration N)) (b : Spacing)
    (r : ℕ) (l : Fin n → Fin N) (q : Fin m → Fin N)
    (f : Test 2 n) (g : Test 2 m) (v : Point 2) :
    cross ν (word ν b r l f) (word ν b r q (translateTest (-v) g)) =
      jointSum ν b (box r) (Fin.append l q) (clusterTensor f g v) -
      jointSum ν b (box r) l f * jointSum ν b (box r) q (translateTest (-v) g) := by
  simp only [cross, ← word_clusterTensor, integral_word]

theorem JointConvergence.clusterGap_le_of_eventually (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (ha : Vanishing a) (l : Fin n → Fin N) (q : Fin m → Fin N)
    (f : Test 2 n) (g : Test 2 m) (v : Point 2) {K : ℝ}
    (hb : ∀ᶠ p in L,
      let F := word ν (a p.1) p.2 l f
      let G := word ν (a p.1) p.2 q (translateTest (-v) g)
      ‖cross ν F G‖ ≤ K * Real.sqrt (meanSquare ν F * meanSquare ν G)) :
    ‖clusterGap M l q f g v‖ ≤ K * Real.sqrt (Critical.wordSquare M l f *
      Critical.wordSquare M q g) := by
  have := h.neBot
  have ht' := h.translation ht hp he ha q (-v) g _ (translateTest_apply _ _)
  have hj := (h.tendsto (n+m) (Fin.append l q) (clusterTensor f g v)).sub
    ((h.tendsto n l f).mul (h.tendsto m q (translateTest (-v) g)))
  have hs := ((h.wordSquare l f).mul (h.wordSquare q (translateTest (-v) g))).sqrt.const_mul K
  rw [ht'] at hj
  rw [h.wordSquare_translate ht hp he ha] at hs
  apply le_of_tendsto_of_tendsto hj.norm hs
  filter_upwards [hb] with p hbound
  dsimp only at hbound
  rw [cross_word] at hbound
  exact hbound

/-- Uniform in the displacement, including displacements where the
supports overlap. -/
theorem JointConvergence.clusterGap_le (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (ha : Vanishing a) (l : Fin n → Fin N) (q : Fin m → Fin N)
    (f : Test 2 n) (g : Test 2 m) (v : Point 2) :
    ‖clusterGap M l q f g v‖ ≤ 4 * Real.sqrt (Critical.wordSquare M l f *
      Critical.wordSquare M q g) :=
  h.clusterGap_le_of_eventually ht hp he ha l q f g v (Eventually.of_forall fun _ =>
    cross_le ν (continuous_word _ _ _ _ _) (continuous_word _ _ _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
