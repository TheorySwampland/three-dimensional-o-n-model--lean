module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Read

/-! For a fixed normalized rule the aggregate error of private
sampling carries an arbitrarily small coefficient multiplying
the input distance squared, uniformly in the fine scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise

open MeasureTheory Filter Critical Layer.Match
open Layer.Band.Tree (one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
    {Δ L η t : ℝ} {T : (I → ℝ) → Law B}

theorem step (hΔ : Δ < 3/4) (hT : ∀ a, Control (fun x => (T x).mass a) L)
    (W : ℝ) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
    ∀ {A : Type} [Fintype A] {ν : ProbabilityMeasure Ω} {o : Site} {l : ℕ}
      {P Q : Sensor A o l} {H : Fin 2 → A → ℝ} {F G : Fin 2 → Ω → ℝ}
      {d : ℝ} {w : I → Site → ℝ},
      (∀ k, ∀ x ∈ box m, |w k x| ≤ W/(width m:ℝ)^3) →
      (∀ j, Continuous (F j)) → (∀ j, Continuous (G j)) →
      Draw.Marker P H F → Draw.Marker Q H G →
      (∀ i, (∫ σ, (P.distance Q i σ)^2 ∂ν.toMeasure) ≤ d^2) →
      ∀ (j : I → Fin 2) (i : Site),
      let U := average o l m F z w j i
      let V := average o l m G z w j i
      let K := Draw.step m H z w j T
      (∫ σ, ((one P m K).output.distance (one Q m K).output i σ)^2 ∂ν.toMeasure) ≤
        2 * (∫ σ, Draw.variation (T (U σ)) (T (V σ))^2 ∂ν.toMeasure) + η * d^2 := by
  filter_upwards [decay B I L |W| hΔ hη] with m hm
  intro z A _ ν o l P Q H F G d w hw hf hg hp hq hd j i
  have hz : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb : 0 ≤ height |W| Δ m := by unfold height; positivity
  have he (k) (x) (hx : x ∈ box m) : |w k x * z| ≤ height |W| Δ m := by
    rw [abs_mul,abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_right
      ((hw k x hx).trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))) hz
  exact (integrate hT hb he hf hg hp hq hd j i).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (sq_nonneg d)))

theorem fixed (hΔ : Δ < 3/4) (hT : ∀ a, ContDiff ℝ 2 (fun x => (T x).mass a))
    (ht : 0 < t) (f : I → RealTest) (j : I → Fin 2) (g : J → RealTest) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
    ∀ {A : Type} [Fintype A] {ν : ProbabilityMeasure Ω} {o : Site} {l : ℕ}
      {P Q : Sensor A o l} {H : Fin 2 → A → ℝ} {F G : Fin 2 → Ω → ℝ} {d : ℝ},
      (∀ j, Continuous (F j)) → (∀ j, Continuous (G j)) →
      Draw.Marker P H F → Draw.Marker Q H G →
      (∀ i, (∫ σ, (P.distance Q i σ)^2 ∂ν.toMeasure) ≤ d^2) →
      ∀ i : Site,
      let U := average o l m F z (Stair.coefficient m f g) (Stair.color J j) i
      let V := average o l m G z (Stair.coefficient m f g) (Stair.color J j) i
      let K := Stair.update m H z f j T g t
      let D := Normalize.table J t T
      (∫ σ, ((one P m K).output.distance (one Q m K).output i σ)^2 ∂ν.toMeasure) ≤
        2 * (∫ σ, Draw.variation (D (U σ)) (D (V σ))^2 ∂ν.toMeasure) + η * d^2 := by
  obtain ⟨L,hL,h⟩ := Normalize.regular J ht hT
  have hu (a) : Control (fun x => (Normalize.table J t T x).mass a) L :=
    ⟨hL,(h a).1,(h a).2⟩
  obtain ⟨W,hw⟩ := Stair.weights f g
  filter_upwards [step hΔ hu W hη] with m hm
  intro z A _ ν o l P Q H F G d hf hg hp hq hd i
  exact hm (hw m) hf hg hp hq hd (Stair.color J j) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise
