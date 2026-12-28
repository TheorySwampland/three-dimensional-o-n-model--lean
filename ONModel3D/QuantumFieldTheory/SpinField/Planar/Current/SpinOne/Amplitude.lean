module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.ThreePoint

/-!
# The amplitude is read from the spin-one square

Split the current between two antipodal spins. A dilation by the square
root of the width turns this four-point function into the reflected
square of the antisymmetric pair, whose limit is the splitting parameter.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix Multiple
open scoped Topology

variable {G : Mixed} {K : Kernel 2} {Δ B r h : ℝ} {i j : Fin 2}

private abbrev pole : Point 2 := axis 0

private theorem pole_radius : radius pole = 1 := by simp [axis, radius, Pi.single_apply]

private theorem pole_ne : pole ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [axis] at this

private def frame (r : ℝ) : Config 2 4 := ![r⁻¹ • pole, -(r⁻¹ • pole), r • pole, -(r • pole)]

private theorem frame_injective (hr : 0 < r) (hr' : r < 1) : Function.Injective (frame r) :=
  Stress.Shear.shell_distinct hr hr' ⟨pole, pole_radius⟩ ⟨pole, pole_radius⟩

private def order : Equiv.Perm (Fin 4) where
  toFun := ![3, 2, 0, 1]
  invFun := ![2, 3, 1, 0]
  left_inv := by decide
  right_inv := by decide

private theorem spin_transform {n : ℕ} (Q : Frame 2) (l : Fin n → Fin 2) :
    ScalarCurrentKernel.transform (A := Unit) Q ∘ (spin ∘ l) = spin ∘ l := rfl

/-- The antipodal configuration at half-width r² and the frame at radius
r differ by a dilation and a permutation. -/
private theorem four_scaled (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hr : 0 < r) (hr' : r < 1) (l : Fin 4 → Fin 2) :
    G 4 (spin ∘ l ∘ order) ![-(r ^ 2 • pole), r ^ 2 • pole, pole, -pole] =
      r ^ (-(4 * Δ)) * G 4 (spin ∘ l) (frame r) := by
  have hf := frame_injective hr hr'
  have hs := hc.correlations.primary.similarity 4 (spin ∘ l ∘ order) (frame r ∘ order)
    (hf.comp order.injective) 1 0 r (by simp) hr
  have hp := hc.correlations.permutation 4 (spin ∘ l) (frame r) hf order
  have hx : (fun k => r • (1 : Frame 2).mulVec ((frame r ∘ order) k) + 0) =
      ![-(r ^ 2 • pole), r ^ 2 • pole, pole, -pole] := by
    funext k
    fin_cases k <;> simp [frame, order, smul_smul, sq, hr.ne']
  have hw : (∑ k, ScalarCurrentKernel.dimension (d := 2) (I := SpinVector) (A := Unit)
      (fun _ => Δ) ((spin ∘ l ∘ order) k)) = 4 * Δ := by
    simp [ScalarCurrentKernel.dimension, spin]
  rw [spin_transform, hx, hw] at hs
  rw [hs]
  exact congrArg _ hp

/-- Difference of the two outer color orders. -/
private def reading (G : Mixed) (Δ B h : ℝ) : ℝ :=
  splitPair G Δ B h pole 0 ![spin 0, spin 1] ![pole, -pole] -
    splitPair G Δ B h pole 0 ![spin 1, spin 0] ![pole, -pole]

private def colors (a b c d : Fin 2) : Fin 4 → Fin 2 := ![a, b, c, d]

private theorem four_labels (a b c d : Fin 2) :
    Fin.cons (α := fun _ => Label) (spin a) (Fin.cons (α := fun _ => Label) (spin b)
      ![spin c, spin d]) = spin ∘ colors c d b a ∘ order := by
  funext k
  fin_cases k <;> rfl

private theorem four_points (h : ℝ) :
    Fin.cons (α := fun _ => Point 2) (0 - h • pole) (Fin.cons (α := fun _ => Point 2)
      (0 + h • pole) ![pole, -pole]) = ![-(h • pole), h • pole, pole, -pole] := by
  funext k
  fin_cases k <;> simp

private theorem width_factor (hr : 0 < r) (Δ B : ℝ) :
    (2 * r ^ 2) ^ (2 * Δ - 2) / (8 * Real.pi * B) * r ^ (-(4 * Δ)) =
      ((2 : ℝ) ^ (2 * Δ - 2))⁻¹ / (2 * Real.pi * B) *
        ((2 * r) ^ (2 * Δ - 2) / 2 * r ^ (-2 * Δ)) ^ 2 := by
  have hT := (Real.rpow_pos_of_pos two_pos (2 * Δ - 2)).ne'
  have hR := (Real.rpow_pos_of_pos hr (2 * Δ)).ne'
  have h₁ : (r ^ 2) ^ (2 * Δ - 2) = (r ^ (2 * Δ)) ^ 2 / r ^ 4 := by
    rw [Real.rpow_sub (by positivity), ← Real.rpow_natCast_mul hr.le, mul_comm ((2 : ℕ) : ℝ),
      Real.rpow_mul_natCast hr.le, Real.rpow_ofNat]
    ring
  have h₂ : r ^ (-(4 * Δ)) = ((r ^ (2 * Δ)) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr.le, ← Real.rpow_mul_natCast hr.le]
    congr 2
    push_cast
    ring
  have h₃ : r ^ (2 * Δ - 2) = r ^ (2 * Δ) / r ^ 2 := by
    rw [Real.rpow_sub hr, Real.rpow_ofNat]
  have h₄ : r ^ (-2 * Δ) = (r ^ (2 * Δ))⁻¹ := by
    rw [neg_mul, Real.rpow_neg hr.le]
  rw [Real.mul_rpow two_pos.le (by positivity), Real.mul_rpow two_pos.le hr.le, h₁, h₂, h₃, h₄]
  field_simp
  norm_num

private theorem reading_eq (hG : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (spin ∘ l) x = K 4 l x)
    (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (B : ℝ) (hr : 0 < r) (hr' : r < 1) :
    reading G Δ B (r ^ 2) = -(((2 : ℝ) ^ (2 * Δ - 2))⁻¹ / (2 * Real.pi * B) *
      spinOneSquare (K 4) Δ pole r) := by
  have he (a b c d : Fin 2) :
      G 4 (Fin.cons (spin a) (Fin.cons (spin b) ![spin c, spin d]))
        (Fin.cons (0 - r ^ 2 • pole) (Fin.cons (0 + r ^ 2 • pole) ![pole, -pole])) =
      r ^ (-(4 * Δ)) * K 4 (colors c d b a) (frame r) := by
    rw [four_labels, four_points, four_scaled hc hr hr', hG _ _ (frame_injective hr hr')]
  have hd : spinOneSquare (K 4) Δ pole r = ((2 * r) ^ (2 * Δ - 2) / 2 * r ^ (-2 * Δ)) ^ 2 *
      (K 4 (colors 0 1 0 1) (frame r) - K 4 (colors 0 1 1 0) (frame r) -
        K 4 (colors 1 0 0 1) (frame r) + K 4 (colors 1 0 1 0) (frame r)) := rfl
  simp only [reading, splitPair, he, hd]
  linear_combination (K 4 (colors 0 1 1 0) (frame r) - K 4 (colors 0 1 0 1) (frame r) -
    K 4 (colors 1 0 1 0) (frame r) + K 4 (colors 1 0 0 1) (frame r)) * width_factor hr Δ B

private theorem tendsto_sq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.pow 2
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact pow_pos (show 0 < r from hr) _

/-- The unit of the splitting is the spin-one square, so the amplitude is
a universal number. -/
theorem amplitude_of_splitting (hG : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4),
      Function.Injective x → G 4 (spin ∘ l) x = K 4 l x)
    (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (hs : HasSingleSplitting G Δ B)
    (hB : B ≠ 0) (h₁ : HasSpinOne (K 4) Δ B) :
    pairAmplitude G Δ 0 1 = -1 / (4 * Real.pi) := by
  have ha := antipodal_apart pole_ne
  have hi : Function.Injective (Fin.cons (0 : Point 2) ![pole, -pole]) := apart_injective ha
  have ht := ((hs 2 ![spin 0, spin 1] _ 0 hi pole pole_radius).sub
    (hs 2 ![spin 1, spin 0] _ 0 hi pole pole_radius)).comp tendsto_sq
  have hu := ((h₁ pole pole_radius).const_mul
    (((2 : ℝ) ^ (2 * Δ - 2))⁻¹ / (2 * Real.pi * B))).neg
  have he := tendsto_nhds_unique (ht.congr' ?_) hu
  · change triple G 0 1 0 pole (-pole) pole - triple G 1 0 0 pole (-pole) pole = _ at he
    have hT := (Real.rpow_pos_of_pos two_pos (2 * Δ - 2)).ne'
    have hp : (2 : ℝ) ^ (2 * Δ - 1) = 2 * 2 ^ (2 * Δ - 2) := by
      rw [show 2 * Δ - 1 = 1 + (2 * Δ - 2) by ring, Real.rpow_add two_pos, Real.rpow_one]
    rw [triple_shape hc ha, triple_shape hc ha, pairAmplitude_swap hc 0 1, shape_reference, hp] at he
    field_simp at he ⊢
    linarith only [he]
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one)] with r hr hr'
    exact reading_eq hG hc B hr hr'

/-- All ordered component pairs of the current three-point function. -/
theorem threePoint_of_splitting (hG : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4),
      Function.Injective x → G 4 (spin ∘ l) x = K 4 l x)
    (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (hs : HasSingleSplitting G Δ B)
    (hB : B ≠ 0) (h₁ : HasSpinOne (K 4) Δ B) : HasCurrentThreePoint G Δ :=
  threePoint_of_amplitude hc (amplitude_of_splitting hG hc hs hB h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
