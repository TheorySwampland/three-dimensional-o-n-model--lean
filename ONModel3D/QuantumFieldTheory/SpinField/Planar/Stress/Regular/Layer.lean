module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.WidthBound

/-!
# Uniform prediction for one frozen magnetic leg

The same prediction bound holds throughout the dyadic decomposition.
Only nonterminal layers require separation. At the final layer the
comparison between the physical stencil width and the layer radius
replaces this condition.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

open WallGate (Cost)
open ContactGrid (window baseRatio baseRatio_pos layer_width_lower layer_width_le)

namespace SmallWindow

variable {ε F G d ζ : ℝ} {a : ℕ → Spacing} {T : Tensor}

theorem readPart_window_prediction_layer (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hD : Calibrated ν Δ B z D) {c : Part} (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε F) (hs : TemplateStart ν Δ B z c ε G)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (he : ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) H)
    (ha : Vanishing a) (hd : Δ < d) (hd' : d < 1) (hζ : 0 < ζ) (hT : T.IsSymm) :
    ∀ᶠ L : ℝ in atTop, ∃ J : ℝ, 0 < J ∧ ∀ᶠ k in atTop,
      ∀ (j : ℕ) (bottom : Bool) (w : Width),
      AtLayer (stopRadius L (a k) D k (fun _ => w)) j bottom →
      ∀ (n : ℕ) (i : Fin 2), ∀ Y ⊆ box ⌈2 * shellSize j / (a k).val⌉₊, ∀ g : Site → ℝ,
      (∀ y ∈ Y, |g y| ≤ 1) →
      (bottom = false → ∀ y ∈ Y, g y ≠ 0 → shellSize j / 4 < (a k).val * ‖y‖) →
      ⌈4 * shellSize j / (a k).val⌉₊ ≤ n →
      prediction (shellSize j ^ (d + ζ) •
        (readPart Δ B z D (a k) k T c w * window z (a k) i Y g)) n ≤ J := by
  have ho := readPart_window_prediction_outer hν hS h hD hε hf hs hc he ha hd hd' hζ hT
  obtain ⟨C, hC, hc⟩ := hc
  filter_upwards [ho, eventually_ge_atTop (1 : ℝ)] with L hl hL
  have hL₀ := one_pos.trans_le hL
  have hb : 0 < (baseRatio D : ℝ) := Nat.cast_pos.mpr (baseRatio_pos D)
  have hH : 0 < 2 * L * (baseRatio D : ℝ) := by positivity
  obtain ⟨U, hU, hu⟩ := hl
  obtain ⟨V, _, hv⟩ := readPart_window_prediction hν hS h hD hC hc ha hd hd' hζ hH T c
  refine ⟨max U V, lt_max_of_lt_left hU, ?_⟩
  filter_upwards [hu, hv] with k hk hq j bottom w hj n i Y hY g hg hy hn
  cases bottom
  · have hw := mul_le_mul_of_nonneg_left
      (Nat.cast_le (α := ℝ) |>.mpr (widthRadius_le_tensorRadius D k (fun _ => w) c))
      (a k).property.le
    have hr := (mul_le_mul_of_nonneg_left hw hL₀.le).trans hj.1
    exact (hk w _ n i Y hY g hg (hy rfl) hr (shellSize_le_one j) hn).trans (le_max_left _ _)
  · have hr := (inv_mul_le_iff₀ hH).mp (layer_width_lower hL₀ hj c)
    exact (hq w _ n i Y hY g hg (layer_width_le hL hj.1 c) hr
      (shellSize_le_one j) hn).trans (le_max_right _ _)

/-- The same stopping scale works for both cubic types, including
unequal reference widths. -/
theorem readTensor_window_prediction_layer (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε F) (hs : ∀ c, TemplateStart ν Δ B z c ε G)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (he : ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) H)
    (ha : Vanishing a) (hd : Δ < d) (hd' : d < 1) (hζ : 0 < ζ) (hT : T.IsSymm) :
    ∀ᶠ L : ℝ in atTop, ∃ J : ℝ, 0 < J ∧ ∀ᶠ k in atTop,
      ∀ (j : ℕ) (bottom : Bool) (w : Width),
      AtLayer (stopRadius L (a k) D k (fun _ => w)) j bottom →
      ∀ (n : ℕ) (i : Fin 2), ∀ Y ⊆ box ⌈2 * shellSize j / (a k).val⌉₊, ∀ g : Site → ℝ,
      (∀ y ∈ Y, |g y| ≤ 1) →
      (bottom = false → ∀ y ∈ Y, g y ≠ 0 → shellSize j / 4 < (a k).val * ‖y‖) →
      ⌈4 * shellSize j / (a k).val⌉₊ ≤ n →
      prediction (shellSize j ^ (d + ζ) •
        (readTensor Δ B z D (a k) k T (fun _ => w) * window z (a k) i Y g)) n ≤ J := by
  have hp (c : Part) := readPart_window_prediction_layer hν hS h hD hε (hf c) (hs c)
    hc he ha hd hd' hζ hT
  filter_upwards [hp .diagonal, hp .shear] with L hl hl'
  obtain ⟨U, hU, hu⟩ := hl
  obtain ⟨V, hV, hv⟩ := hl'
  refine ⟨U + V, add_pos hU hV, ?_⟩
  filter_upwards [hu, hv] with k hk hk' j bottom w hj n i Y hY g hg hy hn
  have hb (c : Part) : IsBoundedObservable (shellSize j ^ (d + ζ) •
      (readPart Δ B z D (a k) k T c w * window z (a k) i Y g)) :=
    ((IsBoundedObservable.of_continuous (readPart_continuous ..)).mul
      (.of_continuous (ContactGrid.window_continuous ..))).smul _
  rw [readTensor, add_mul, smul_add]
  exact (prediction_add_le (hb .diagonal) (hb .shear) n).trans
    (add_le_add (hk j bottom w hj n i Y hY g hg hy hn)
      (hk' j bottom w hj n i Y hY g hg hy hn))

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
