module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Raised

/-! Reflecting any subset of the exceptional sites preserves the product
uniform reference law. For each sample a suitable such reflection puts
all exceptional squared radii in the upper halves of their intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open Finset MeasureTheory
open scoped unitInterval

variable {V : Type} [Fintype V] [DecidableEq V] {d w : V → ℝ}

/-- Reflect the coordinates of S about the respective interval midpoints. -/
def reflect (S : Finset V) (d w : V → ℝ) : V → ℝ :=
  S.piecewise (d - w) w

def flip (S : Finset V) (q : V → I) (i : V) : I :=
  if i ∈ S then unitInterval.symm (q i) else q i

omit [Fintype V] in
theorem reflect_apply (S : Finset V) (d w : V → ℝ) (i : V) :
    reflect S d w i = if i ∈ S then d i - w i else w i := by
  simp [reflect, piecewise]

omit [Fintype V] in
theorem reflect_mem (S : Finset V) (hw : w ∈ Set.Icc 0 d) :
    reflect S d w ∈ Set.Icc 0 d := by
  have hm (i : V) : reflect S d w i ∈ Set.Icc 0 (d i) := by
    rw [reflect_apply]
    split
    · exact ⟨sub_nonneg.mpr (hw.2 i), sub_le_self _ (hw.1 i)⟩
    · exact ⟨hw.1 i, hw.2 i⟩
  exact ⟨fun i => (hm i).1, fun i => (hm i).2⟩

omit [Fintype V] in
theorem continuous_reflect (S : Finset V) (d : V → ℝ) : Continuous (reflect S d) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ S
  · simp only [reflect_apply, hi, ↓reduceIte]
    exact continuous_const.sub (continuous_apply i)
  · simp only [reflect_apply, hi, ↓reduceIte]
    exact continuous_apply i

omit [Fintype V] in
theorem flip_x (S : Finset V) (d : V → ℝ) (q : V → I) :
    Split.x d (flip S q) = reflect S d (Split.x d q) := by
  funext i
  rw [reflect_apply]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    change d i * ((flip S q i).val) = _
    rw [flip, ite_eq_left hi]
    change d i * (1 - (q i).val) = d i - d i * (q i).val
    ring
  · simp [hi, Split.x, flip]

theorem flip_preserving (S : Finset V) : MeasurePreserving (flip S) volume volume := by
  refine measurePreserving_pi _ _ (f := fun i (z : I) =>
    if i ∈ S then unitInterval.symm z else z) fun i => ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    exact unitInterval.measurePreserving_symm
  · simp only [hi, ↓reduceIte]
    exact MeasurePreserving.id _

theorem mass_reflect (S : Finset V) (d : V → ℝ) {f : (V → ℝ) → ℝ} (hf : Continuous f) :
    (∫ q, f (reflect S d (Split.x d q))) = Split.mass d f := by
  let H := fun q => f (Split.x d q)
  have hH : Continuous H := hf.comp (Split.x_cont d)
  have hp := flip_preserving S
  have he := integral_map hp.aemeasurable (f := H) hH.aestronglyMeasurable
  rw [hp.map_eq] at he
  simp only [H, flip_x] at he
  exact he.symm

omit [Fintype V] in
theorem exists_reflection (B : Finset V) (hw : w ∈ Set.Icc 0 d) :
    ∃ S ∈ B.powerset, ∀ i, 1 / 2 * raised B d w i ≤ reflect S d w i := by
  let S := B.filter fun i => w i < d i / 2
  refine ⟨S, mem_powerset.mpr (filter_subset _ _), fun i => ?_⟩
  rw [reflect_apply]
  by_cases hi : i ∈ B
  · rw [raised_of_mem hi]
    by_cases hs : w i < d i / 2
    · rw [ite_eq_left (mem_filter.mpr ⟨hi, hs⟩)]
      linarith
    · rw [ite_eq_right (show i ∉ S from fun h => hs (mem_filter.mp h).2)]
      linarith
  · rw [raised_of_notMem hi, ite_eq_right (show i ∉ S from fun h => hi (mem_filter.mp h).1)]
    exact mul_le_of_le_one_left (hw.1 i) (by norm_num)

theorem mass_compare (hd : Split.Box d) {f g : (V → ℝ) → ℝ} (hf : Continuous f)
    (hg : Split.Weight d g) {K : ℝ} (hK : 0 ≤ K) (B : Finset V)
    (h : ∀ w ∈ Set.Icc 0 d, ∃ S ∈ B.powerset, f w ≤ K * g (reflect S d w)) :
    Split.mass d f ≤ 2 ^ B.card * (K * Split.mass d g) := by
  let H (S : Finset V) (q : V → I) := K * g (reflect S d (Split.x d q))
  have hi (S) : Integrable (H S) :=
    ((hg.cont.comp ((continuous_reflect S d).comp (Split.x_cont d))).const_mul K)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hL (q : V → I) : f (Split.x d q) ≤ ∑ S ∈ B.powerset, H S q := by
    obtain ⟨S, hs, hl⟩ := h _ (hd.mem q)
    exact hl.trans (single_le_sum (f := fun T => H T q) (fun T _ =>
      mul_nonneg hK (hg.pos _ (reflect_mem T (hd.mem q))).le) hs)
  refine (integral_mono ((hf.comp (Split.x_cont d)).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (integrable_finsetSum B.powerset fun _ _ => hi _) hL).trans_eq ?_
  rw [integral_finsetSum B.powerset fun _ _ => hi _]
  have he (S : Finset V) : (∫ q, H S q) = K * Split.mass d g := by
    rw [show H S = (fun q => K * g (reflect S d (Split.x d q))) from rfl,
      integral_const_mul, mass_reflect S d hg.cont]
  simp only [he, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
