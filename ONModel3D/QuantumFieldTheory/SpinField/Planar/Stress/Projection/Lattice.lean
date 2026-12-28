module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Smear
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Magnetic parity for arbitrary lattice words

The internal symmetry acts on spin labels independently of the center,
width, common multiplier, and component of any tensor slot. The exact
identities allow coincident lattice centers.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Scaling MeasureTheory Construction

/-- Only the internal index on a magnetic slot changes. -/
def colorSlot (e : Equiv.Perm (Fin 2)) : Slot → Slot
  | .spin i => .spin (e i)
  | X => X

theorem colorSlot_id (s : Slot) : colorSlot (Equiv.refl _) s = s := by cases s <;> rfl

theorem colorSlot_label (e : Equiv.Perm (Fin 2)) (s : Slot) :
    continuumLabel (label (colorSlot e s)) =
      Splitting.relabel e (continuumLabel (label s)) := by cases s <;> rfl

variable {D : Calibration} {a : ℕ → Spacing} {n : ℕ}

theorem allowed_colorSlot (e : Equiv.Perm (Fin 2)) {s : Slot} (h : Allowed D a s) :
    Allowed D a (colorSlot e s) := by cases s <;> exact h

theorem reading_color (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing) (k : ℕ)
    (e : Equiv.Perm (Fin 2)) (u : Fin 2 → Bool) {s : Slot} (h : Allowed D a s)
    (σ : SpinConfiguration 2) :
    reading Δ B z D b k s (rotate (Color.action e u).symm σ) =
      Splitting.sign (Color.coeff u) (continuumLabel (label s)) *
        reading Δ B z D b k (colorSlot e s) σ := by
  cases s with
  | spin i =>
    change (z b).val * ((Color.action e u).symm (σ 0).val) i =
      Color.coeff u i * ((z b).val * (σ 0).val (e i))
    exact (congrArg ((z b).val * ·) (Color.action_symm_apply e u (σ 0).val i)).trans
      (mul_left_comm _ _ _)
  | tensor A W =>
    change readTensor Δ B z D b k A W _ = 1 * readTensor Δ B z D b k A W σ
    rw [readTensor_internal, one_mul]
  | probe c X =>
    change Admissible c X at h
    have he : X (rotate (Color.action e u).symm σ) = X σ :=
      h.2.2.2.1 _ σ _ (fun _ => rfl)
    change (multiplier D b c • X) _ = 1 * (multiplier D b c • X) σ
    rw [Pi.smul_apply, he, one_mul]
    rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : Fin n → Slot}

theorem word_color (hν : IsFreeBoundaryState betaChi ν)
    (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing) (k : ℕ)
    (e : Equiv.Perm (Fin 2)) (u : Fin 2 → Bool) (hs : ∀ i, Allowed D a (s i))
    (x : Fin n → Site) :
    word ν Δ B z D b k s x =
      Splitting.character (Color.coeff u) (continuumLabel ∘ label ∘ s) *
        word ν Δ B z D b k (colorSlot e ∘ s) x := by
  let F (t : Fin n → Slot) (σ : SpinConfiguration 2) :=
    ∏ i, reading Δ B z D b k (t i) (QFTInfra.Lattice.MaximalCorrelation.translate (x i) σ)
  have hf : Measurable (F s) :=
    Finset.measurable_fun_prod _ fun i _ => ((reading_bounded Δ B z b k (hs i)).translate (x i)).1
  let U := (Color.action e u).symm
  have hm := (Threshold.reflected hν).2.1 U
  have hi := integral_map hm.aemeasurable hf.aestronglyMeasurable
  rw [hm.map_eq] at hi
  have he (σ : SpinConfiguration 2) : F s (rotate U σ) =
      Splitting.character (Color.coeff u) (continuumLabel ∘ label ∘ s) *
        F (colorSlot e ∘ s) σ := by
    simp only [F, Splitting.character, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => reading_color Δ B z b k e u (hs i)
      (QFTInfra.Lattice.MaximalCorrelation.translate (x i) σ)
  simp only [he, integral_const_mul] at hi
  exact hi

theorem word_odd (hν : IsFreeBoundaryState betaChi ν)
    (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing) (k : ℕ)
    (hs : ∀ i, Allowed D a (s i)) (p : Fin 2 → Bool)
    (hp : Odd (Color.count p (continuumLabel ∘ label ∘ s))) (x : Fin n → Site) :
    word ν Δ B z D b k s x = 0 := by
  have he := word_color hν Δ B z b k (Equiv.refl _) (fun i => !(p i)) hs x
  have hs' : colorSlot (Equiv.refl _) ∘ s = s := funext fun i => colorSlot_id _
  rw [hs', Color.character p _, hp.neg_one_pow, neg_one_mul] at he
  exact neg_eq_self.mp he.symm

theorem word_single (hν : IsFreeBoundaryState betaChi ν)
    (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing) (k : ℕ)
    {s : Fin 1 → Slot} (hs : ∀ i, Allowed D a (s i)) (x : Fin 1 → Site) :
    word ν Δ B z D b k s x = 0 := by
  have hs₀ := hs 0
  cases he : s 0 with
  | spin i =>
    exact word_odd hν Δ B z b k hs (fun _ => true)
      (by simp [Color.count, Color.selected, he, label, continuumLabel]) x
  | tensor A V =>
    rw [he] at hs₀
    change A.IsSymm ∧ _ at hs₀
    simp only [word, Fin.prod_univ_one, he, reading]
    rw [integral_translate hν _ (readTensor_continuous _ _ _ _ _ _ _ _).measurable]
    exact integral_readTensor (Threshold.reflected hν).1.cubic _ _ _ _ _ _ _ hs₀.1 _
  | probe c X =>
    rw [he] at hs₀
    change Admissible c X at hs₀
    simp only [word, Fin.prod_univ_one, he, reading, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_translate hν _ hs₀.1, hs₀.integral_free hν, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
