module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Vacuum

/-! A centered two-spin observation has a bounded reflection square
when the pair shrinks at a fixed positive distance from the mirror. Its
short chord cancels exactly against the product of the two means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (Word frame frame_time frame_twice frame_orthogonal distinct_pair Permutes)
open NonGaussian (wickSum)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {x y : Point 2}

def Wick (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ (l : Fin 4 → Fin 2) {p : Config 2 4}, Function.Injective p →
    |K 4 l p| ≤ wickSum (fun i j => power Δ (p i) (p j))

theorem wick_sub (hw : Wick K Δ) (l : Fin 4 → Fin 2) (x y z u : Point 2)
    (hd : Function.Injective ![x, y, z, u]) :
    K 4 l ![x, y, z, u] - power Δ x y * power Δ z u ≤
      power Δ x z * power Δ y u + power Δ x u * power Δ y z := by
  have h : K 4 l ![x, y, z, u] ≤ power Δ x y * power Δ z u +
      power Δ x z * power Δ y u + power Δ x u * power Δ y z :=
    (le_abs_self _).trans (hw l hd)
  linarith only [h]

def cross (Δ : ℝ) (x y : Point 2) : ℝ :=
  power Δ x (frame.mulVec x) * power Δ y (frame.mulVec y) +
    power Δ x (frame.mulVec y) * power Δ y (frame.mulVec x)

theorem power_reflect (Δ : ℝ) (x y : Point 2) :
    power Δ (frame.mulVec x) (frame.mulVec y) = power Δ x y := by
  rw [power, ← Matrix.mulVec_sub, radius_mulVec frame_orthogonal, power]

theorem doublet_norm
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x) (hw : Wick K Δ)
    (i : Fin 2) (hx : x 0 < 0) (hy : y 0 < 0) (hxy : x ≠ y) :
    reflectedPairing G (doublet i hx hy hxy) (doublet i hx hy hxy) - power Δ x y ^ 2 ≤
      cross Δ x y := by
  let a := doublet i hx hy hxy
  have hd : Function.Injective ![x, y, frame.mulVec x, frame.mulVec y] := by
    have hp : Fin.append (fun j => frame.mulVec (a.point j)) a.point =
        ![x, y, frame.mulVec x, frame.mulVec y] := by
      funext j
      change Fin 4 at j
      fin_cases j
      · exact frame_twice x
      · exact frame_twice y
      · rfl
      · rfl
    rw [← hp]
    exact distinct_pair a a
  have hl : Fin.cons (.inl i) (Fin.cons (.inl i) a.label) =
      Sum.inl (β := Tensor) ∘ ![i, i, i, i] := by
    funext j
    change Fin 4 at j
    fin_cases j <;> rfl
  have hp : Fin.cons x (Fin.cons y a.point) =
      ![x, y, frame.mulVec x, frame.mulVec y] := by
    funext j
    change Fin 4 at j
    fin_cases j <;> rfl
  rw [doublet_pair, hl, hp, hm 4 _ _ hd]
  have h := wick_sub hw ![i, i, i, i] _ _ _ _ hd
  rw [power_reflect, ← pow_two] at h
  exact h

/-- Pairing a single real component against an arbitrary word leaves
only the two cross contractions in the bound. -/
theorem plane_covariance_of_symm
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (h0 : K 0 Fin.elim0 Fin.elim0 = 1) (hu : UnitTwoPoint K Δ) (hw : Wick K Δ)
    (hsym : ∀ a b : Word, reflectedPairing G a b = reflectedPairing G b a)
    (hr : G.IsReflectionPositive)
    (i : Fin 2) (hx : x 0 < 0) (hy : y 0 < 0) (hxy : x ≠ y) (w : Word) :
    |G (w.length + 2) (Fin.cons (.inl i) (Fin.cons (.inl i) w.label))
          (Fin.cons x (Fin.cons y w.point)) -
      power Δ x y * G w.length w.label w.point| ≤
        Real.sqrt (cross Δ x y * reflectedPairing G w w) := by
  have h := subtract_sq_le hr hsym (vacuum_norm hm h0)
    (doublet i hx hy hxy) w (power Δ x y) (doublet_mean hm hu i hx hy hxy)
  rw [doublet_pair, vacuum_left] at h
  exact Real.abs_le_sqrt
    (h.trans (mul_le_mul_of_nonneg_right (doublet_norm hm hw i hx hy hxy) (self_nonneg hr w)))

theorem plane_covariance
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (h0 : K 0 Fin.elim0 Fin.elim0 = 1) (hu : UnitTwoPoint K Δ) (hw : Wick K Δ)
    (he : Permutes G) (hr : G.IsReflectionPositive)
    (hS : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Similar G Δ l)
    (i : Fin 2) (hx : x 0 < 0) (hy : y 0 < 0) (hxy : x ≠ y) (w : Word) :
    |G (w.length + 2) (Fin.cons (.inl i) (Fin.cons (.inl i) w.label))
          (Fin.cons x (Fin.cons y w.point)) -
      power Δ x y * G w.length w.label w.point| ≤
        Real.sqrt (cross Δ x y * reflectedPairing G w w) :=
  plane_covariance_of_symm hm h0 hu hw (pairing_symm he hS) hr i hx hy hxy w

theorem continuous_power {p q : Point 2} (hne : p ≠ q) :
    ContinuousAt (fun z : Point 2 × Point 2 => power Δ z.1 z.2) (p, q) := by
  have hc := continuous_radius.comp
    (continuous_fst.sub continuous_snd : Continuous fun z : Point 2 × Point 2 => z.1 - z.2)
  exact hc.continuousAt.rpow_const (Or.inl (radius_pos (sub_ne_zero.mpr hne)).ne')

theorem continuous_cross (hx : x 0 < 0) (Δ : ℝ) :
    ContinuousAt (fun z : Point 2 × Point 2 => cross Δ z.1 z.2) (x, x) := by
  have hn : x ≠ frame.mulVec x := by
    intro h
    have he := congrFun h 0
    rw [frame_time] at he
    linarith
  have hc := continuous_power (Δ := Δ) hn
  have hf : Continuous (frame.mulVec : Point 2 → Point 2) :=
    continuous_const.matrix_mulVec continuous_id
  have hh₁ : ContinuousAt (fun z : Point 2 × Point 2 => power Δ z.1 (frame.mulVec z.1)) (x, x) :=
    hc.comp (x := (x, x)) (f := fun z : Point 2 × Point 2 => (z.1, frame.mulVec z.1))
      (continuous_fst.prodMk (hf.comp continuous_fst)).continuousAt
  have hh₂ : ContinuousAt (fun z : Point 2 × Point 2 => power Δ z.2 (frame.mulVec z.2)) (x, x) :=
    hc.comp (x := (x, x)) (f := fun z : Point 2 × Point 2 => (z.2, frame.mulVec z.2))
      (continuous_snd.prodMk (hf.comp continuous_snd)).continuousAt
  have hh₃ : ContinuousAt (fun z : Point 2 × Point 2 => power Δ z.1 (frame.mulVec z.2)) (x, x) :=
    hc.comp (x := (x, x)) (f := fun z : Point 2 × Point 2 => (z.1, frame.mulVec z.2))
      (continuous_fst.prodMk (hf.comp continuous_snd)).continuousAt
  have hh₄ : ContinuousAt (fun z : Point 2 × Point 2 => power Δ z.2 (frame.mulVec z.1)) (x, x) :=
    hc.comp (x := (x, x)) (f := fun z : Point 2 × Point 2 => (z.2, frame.mulVec z.1))
      (continuous_snd.prodMk (hf.comp continuous_fst)).continuousAt
  exact (hh₁.mul hh₂).add (hh₃.mul hh₄)

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
