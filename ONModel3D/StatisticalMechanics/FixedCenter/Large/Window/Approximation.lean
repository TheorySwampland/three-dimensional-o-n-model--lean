module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Wave
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Positivity

/-! Uniform approximation of a continuous reading on the unit cube by finite
waves with almost the same bound on the whole space. The waves are polynomials
in the sines of the coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

namespace Wave

variable {κ : Type*} [Fintype κ]

def const (κ : Type*) (x : ℝ) : Wave κ where
  Index := Unit
  finite := inferInstance
  coeff := fun _ => x
  freq := fun _ _ => 0
  phase := fun _ => 0

theorem const_value (x : ℝ) (u : κ → ℝ) : (const κ x).value u = x := by
  refine (Fintype.sum_unique (ι := Unit) _).trans ?_
  simp [const, angle]

/-- The sine of one coordinate. -/
def sine [DecidableEq κ] (k : κ) : Wave κ where
  Index := Unit
  finite := inferInstance
  coeff := fun _ => 1
  freq := fun _ => Pi.single k 1
  phase := fun _ => -(Real.pi / 2)

theorem sine_value [DecidableEq κ] (k : κ) (u : κ → ℝ) : (sine k).value u = Real.sin (u k) := by
  have h : ∑ l, (Pi.single k (1:ℝ) : κ → ℝ) l * u l = u k := by
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_mul]) (by simp)]
    rw [Pi.single_eq_same, one_mul]
  refine (Fintype.sum_unique (ι := Unit) _).trans ?_
  simp only [sine, angle, h, one_mul]
  rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two]

def add (w v : Wave κ) : Wave κ where
  Index := w.Index ⊕ v.Index
  finite := inferInstance
  coeff := Sum.elim w.coeff v.coeff
  freq := Sum.elim w.freq v.freq
  phase := Sum.elim w.phase v.phase

theorem add_value (w v : Wave κ) (u : κ → ℝ) : (w.add v).value u = w.value u + v.value u :=
  Fintype.sum_sum_type _

def mul (w v : Wave κ) : Wave κ where
  Index := (w.Index × v.Index) ⊕ (w.Index × v.Index)
  finite := inferInstance
  coeff := Sum.elim (fun m => w.coeff m.1 * v.coeff m.2 / 2) (fun m => w.coeff m.1 * v.coeff m.2 / 2)
  freq := Sum.elim (fun m k => w.freq m.1 k + v.freq m.2 k) (fun m k => w.freq m.1 k - v.freq m.2 k)
  phase := Sum.elim (fun m => w.phase m.1 + v.phase m.2) (fun m => w.phase m.1 - v.phase m.2)

theorem mul_value (w v : Wave κ) (u : κ → ℝ) : (w.mul v).value u = w.value u * v.value u := by
  have h1 (m : w.Index × v.Index) : (w.mul v).angle (Sum.inl m) u =
      w.angle m.1 u + v.angle m.2 u := by
    simp only [angle, mul, Sum.elim_inl, add_mul, Finset.sum_add_distrib]
    ring
  have h2 (m : w.Index × v.Index) : (w.mul v).angle (Sum.inr m) u =
      w.angle m.1 u - v.angle m.2 u := by
    simp only [angle, mul, Sum.elim_inr, sub_mul, Finset.sum_sub_distrib]
    ring
  refine (Fintype.sum_sum_type _).trans ?_
  rw [value, value, Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  simp only [mul, Sum.elim_inl, Sum.elim_inr]
  ring

/-- The point of the cube with the sines of the coordinates. -/
def sines (u : κ → ℝ) (k : κ) : Set.Icc (-1:ℝ) 1 := ⟨Real.sin (u k), Real.sin_mem_Icc _⟩

/-- Continuous functions of the sines which are finite waves. -/
def algebra (κ : Type*) [Fintype κ] : Subalgebra ℝ C(κ → Set.Icc (-1:ℝ) 1, ℝ) where
  carrier := {g | ∃ w : Wave κ, ∀ u, w.value u = g (sines u)}
  mul_mem' := by
    rintro f g ⟨w, hw⟩ ⟨v, hv⟩
    exact ⟨w.mul v, fun u => by rw [mul_value, hw, hv]; rfl⟩
  add_mem' := by
    rintro f g ⟨w, hw⟩ ⟨v, hv⟩
    exact ⟨w.add v, fun u => by rw [add_value, hw, hv]; rfl⟩
  algebraMap_mem' x := ⟨const κ x, fun u => const_value x u⟩

theorem algebra_separates : (algebra κ).SeparatesPoints := by
  classical
  intro x y hxy
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hxy
  let g : C(κ → Set.Icc (-1:ℝ) 1, ℝ) :=
    ⟨fun x => (x k : ℝ), continuous_subtypeVal.comp (continuous_apply k)⟩
  refine ⟨g, ⟨g, ⟨sine k, fun u => sine_value k u⟩, rfl⟩, fun h => hk (Subtype.ext h)⟩

/-- Restriction of a real number to the unit interval. -/
def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem clip_mem (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_eq {x : ℝ} (h : |x| ≤ 1) : clip x = x := by
  rw [abs_le] at h
  rw [clip, min_eq_right h.2, max_eq_right h.1]

theorem continuous_clip : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Approximation on the cube with a bound on the whole space. -/
theorem exists_near {Y : (κ → ℝ) → ℝ} (hY : Continuous Y) {A : ℝ}
    (hA : ∀ u, (∀ k, |u k| ≤ 1) → |Y u| ≤ A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : Wave κ, (∀ u, |w.value u| ≤ A + δ) ∧
      ∀ u, (∀ k, |u k| ≤ 1) → |w.value u - Y u| ≤ δ := by
  let q (x : κ → Set.Icc (-1:ℝ) 1) (k : κ) : ℝ := clip (Real.arcsin (x k))
  have hq : Continuous q := continuous_pi fun k => continuous_clip.comp
    (Real.continuous_arcsin.comp (continuous_subtypeVal.comp (continuous_apply k)))
  let f : C(κ → Set.Icc (-1:ℝ) 1, ℝ) := ⟨fun x => Y (q x), hY.comp hq⟩
  obtain ⟨⟨g, w, hw⟩, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (algebra κ) algebra_separates f δ hδ
  have hn (x) : |g x - f x| ≤ δ := ((g - f).norm_coe_le_norm x).trans hg.le
  refine ⟨w, fun u => ?_, fun u hu => ?_⟩
  · rw [hw]
    have h1 := hn (sines u)
    have h2 : |f (sines u)| ≤ A := hA _ fun k => clip_mem _
    have h3 := abs_add_le (g (sines u) - f (sines u)) (f (sines u))
    rw [sub_add_cancel] at h3
    linarith only [h1, h2, h3]
  · have h1 := hn (sines u)
    have he : q (sines u) = u := by
      funext k
      have h2 := abs_le.mp (hu k)
      have h3 : (1:ℝ) ≤ Real.pi / 2 := by linarith only [Real.two_le_pi]
      change clip (Real.arcsin (Real.sin (u k))) = u k
      rw [Real.arcsin_sin (by linarith only [h2.1, h3]) (by linarith only [h2.2, h3]), clip_eq (hu k)]
    rw [hw]
    change |g (sines u) - Y (q (sines u))| ≤ δ at h1
    rwa [he] at h1

end Wave

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
