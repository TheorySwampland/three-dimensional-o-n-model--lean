module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Window

/-! Discarding paths with large final magnetic loss costs at most
half the mass of a sufficiently large hit. All smaller radii visited
earlier on a retained path are controlled by the same clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Loss

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {b : I} {A : I → Prop} {ε : ℝ}

theorem half (T : Finset α) (P : α → I) (hq : 0 ≤ q) (a : I) (hb : ¬ A b)
    (he : 0 < ε)
    (h : 2*(incurred G q T P a b).toReal ≤ ε * (reach G q a b A).toReal) :
    (reach G q a b A).toReal ≤ 2 * (kept G q a b A (damage G q T P) ε).toReal := by
  have hk : kept G q a b A (damage G q T P) ε ≠ ⊤ :=
    ne_top_of_le_ne_top (reach_finite G hq) (kept_le G hq a hb _ _)
  have hc : ENNReal.ofReal ε * kept G q a b A (damage G q T P) ε ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk
  have hi := incurred_finite G T P hq a b
  have hl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hc,hi⟩) (markov G T P hq a hb ε)
  rw [ENNReal.toReal_add hc hi, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal he.le] at hl
  apply le_of_mul_le_mul_left _ he
  linarith only [h,hl]

variable {V : Type} [Fintype V] [DecidableEq V]

theorem retained (g : Bridge.Graph V E) (S : Finset V) {t : ℝ} (ht : 0 ≤ t)
    {r : Option V → ℝ} (hr : 0 ≤ r) (a : V) {B : Option V → Prop} (hb : ¬ B none)
    (T : Finset α) (P : α → V) (hn : 0 < (T.card:ℝ)) (he : 0 < ε) {f : ℝ}
    (hm : ∀ i ∈ T, response (ghost g S ht) r (some (P i)) none ≤ f)
    (h : 2 * (f * ((∑ i ∈ T, response g (r ∘ some) a (P i)) / T.card)) ≤
      ε * (reach (ghost g S ht) r (some a) none B).toReal) :
    (reach (ghost g S ht) r (some a) none B).toReal ≤
      2 * (kept (ghost g S ht) r (some a) none B
        (damage (ghost g S ht) r T (some ∘ P)) (ε * (T.card:ℝ)^2)).toReal := by
  refine half _ T _ hr _ hb (by positivity) ?_
  have hu := (mul_le_mul_of_nonneg_left (window g S ht T P hr a hn hm)
    (by norm_num : (0:ℝ) ≤ 2)).trans h
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_right_comm ε] at hu
  exact hu

end Loss
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
