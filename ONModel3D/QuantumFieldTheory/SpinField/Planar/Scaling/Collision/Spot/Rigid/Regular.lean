module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Definition

/-! The shift and level arguments of Harmonic.Spatial for a general
reading satisfying the cut estimate. Two outward moves compare arbitrary
signed displacements. Two adjacent cuts then isolate a single level. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Filter NonGaussian Harmonic QFTInfra.Foundation
open Harmonic.Spatial
open scoped Topology

universe u
variable {ι : Type} {F : ℕ → (ι → Site) → ℝ} {α : Type u} {f : Filter α} {v : α → ℕ}
    {X : ι → Point 2} {p : Projection} {P : ι → Prop} [DecidablePred P] {t : ℝ}
    {x y : α → ι → Site} {m : α → ℕ} {d : α → ℤ}

private theorem Motion.outward (h : Motion.{u} F) (hv : Tendsto v f atTop)
    (hi : Function.Injective X) (hc : Cuts p P t X 0) (hx : Lift f v x X)
    (hm : Tendsto (fun a => (m a : ℝ) / 2^(v a)) f (𝓝 0)) :
    Tendsto (fun a => F (v a) (x a) - F (v a) (move p P (fun a => -(m a : ℤ)) x a))
      f (𝓝 0) := by
  obtain ⟨K,_,he⟩ := h hv hi hc
  have ht := hm.const_mul K
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [he x hx] with a ha
  rw [Real.norm_eq_abs]
  exact ha (m a)

/-- Displacements of either sign with vanishing physical length. -/
theorem Motion.shift (h : Motion.{u} F) (hv : Tendsto v f atTop)
    (hi : Function.Injective X) (hc : Cuts p P t X 0) (hx : Lift f v x X)
    (hd : Tendsto (fun a => (d a : ℝ) / 2^(v a)) f (𝓝 0)) :
    Tendsto (fun a => F (v a) (x a) - F (v a) (move p P d x a)) f (𝓝 0) := by
  have hn : Tendsto (fun a => ((-d a : ℤ) : ℝ) / 2^(v a)) f (𝓝 0) := by
    simpa only [Int.cast_neg,neg_div,neg_zero] using hd.neg
  have he : move p P (fun a => -((d a).toNat : ℤ)) (move p P d x) =
      move p P (fun a => -((-d a).toNat : ℤ)) x := by
    funext a i
    by_cases hp : P i
    · simp only [move,Word.splitSites,ite_eq_left hp]
    simp only [move,Word.splitSites,ite_eq_right hp,← add_assoc,← add_smul]
    rw [show -((d a).toNat : ℤ) + d a = -((-d a).toNat : ℤ) by omega]
  have h₁ := h.outward hv hi hc hx (positive_step hn)
  have h₂ := h.outward hv hi hc (hx.still p P hd) (positive_step hd)
  rw [he] at h₂
  simpa only [sub_sub_sub_cancel_right,sub_zero] using h₁.sub h₂

variable [Fintype ι]

private theorem Motion.level [DecidableEq ι] (h : Motion.{u} F) (hv : Tendsto v f atTop)
    (hi : Function.Injective X) (hp : Function.Injective (p.height ∘ X)) (i : ι)
    (hx : Lift f v x X) (hd : Tendsto (fun a => (d a : ℝ) / 2^(v a)) f (𝓝 0)) :
    Tendsto (fun a => F (v a) (x a) - F (v a) (isolated i p d x a)) f (𝓝 0) := by
  obtain ⟨t,ht⟩ := level_lt p X i
  obtain ⟨s,hs⟩ := level_le p X i
  let A := fun a => p.height (X i) < p.height (X a)
  let B := fun a => p.height (X i) ≤ p.height (X a)
  have hn : Tendsto (fun a => ((-d a : ℤ) : ℝ) / 2^(v a)) f (𝓝 0) := by
    simpa only [Int.cast_neg,neg_div,neg_zero] using hd.neg
  have he : move p B (fun a => -d a) (move p A d x) = isolated i p d x := by
    funext a k
    rcases lt_trichotomy (p.height (X i)) (p.height (X k)) with hk|hk|hk
    · have hne : k ≠ i := fun eq => hk.ne (eq ▸ rfl)
      simp only [A,B,move,Word.splitSites,isolated,ite_eq_left hk,ite_eq_left hk.le,ite_eq_right hne]
    · have hik : i = k := hp hk
      subst k
      simp [A,B,move,Word.splitSites,isolated]
    · have hne : k ≠ i := fun eq => hk.ne (eq ▸ rfl)
      simp [A,B,move,Word.splitSites,isolated,hk.not_ge,hk.not_gt,hne]
  rw [← he]
  simpa only [A,B,sub_add_sub_cancel,add_zero] using
    (h.shift hv hi ht hx hd).add (h.shift hv hi hs (hx.still p A hd) hn)

/-- Replace the representatives one coordinate at a time when all three
coordinate projections separate the positions. -/
theorem Motion.regular (h : Motion.{u} F) (hv : Tendsto v f atTop)
    (hi : Function.Injective X) (hp : Spatial.Regular X)
    (hx : Lift f v x X) (hy : Lift f v y X) :
    Tendsto (fun a => F (v a) (x a) - F (v a) (y a)) f (𝓝 0) := by
  classical
  have ht (T : Finset (ι × Fin 3)) :
      Tendsto (fun a => F (v a) (x a) - F (v a) (mix T x y a)) f (𝓝 0) := by
    induction T using Finset.induction_on with
    | empty =>
      rw [show mix ∅ x y = x by funext a i j; simp [mix]]
      simp only [sub_self]
      exact tendsto_const_nhds
    | @insert ij T _ ih =>
      obtain ⟨i,j⟩ := ij
      rw [Spatial.update]
      have hj : Function.Injective ((axis j).height ∘ X) := fun _ _ he =>
        hp j (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he)
      have hm := hx.mix hy T
      have hd : Tendsto (fun a => ((y a i j - mix T x y a i j : ℤ) : ℝ) / 2^(v a)) f (𝓝 0) := by
        simpa only [Int.cast_sub,sub_div,sub_self] using (hy.coord i j).sub (hm.coord i j)
      simpa only [sub_add_sub_cancel,add_zero] using ih.add (h.level hv hi hj i hm hd)
  have he := ht Finset.univ
  rwa [show mix Finset.univ x y = y by funext a i j; simp [mix]] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
