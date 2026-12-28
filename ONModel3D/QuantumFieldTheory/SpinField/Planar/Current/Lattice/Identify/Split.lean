module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector.Result

/-!
# The current of a conformal mixed kernel as a radial vector

Reflection positivity bounds the reading of one current at the origin
by the magnetic norm. Scale covariance gives the exact energy two.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction Stress
open Critical.Interaction hiding radius
open Stress.Geometry Matrix
open Stress.Conservation (frame)
open Current.SpinOne
open Stress.Insertion.Radial (Word axisTime chart chart_injective chart_positive chart_mirror
  shift_ne UnitRadius BoundedOrbit flow flow_symm inner_vector_ext external)
open Stress.Multiple.Expansion (Mode)
open Stress.Shear.Positive (Magnetic outside)
open scoped RealInnerProductSpace

variable {G : Mixed} {K : Kernel 2} {Δ : ℝ} {n : ℕ} {i : Fin 3}

/-- One polarized current at the center of the half-space. -/
def centralWord (w : Point 2) : MixedWord where
  length := 1
  label := ![.inr ((), w)]
  point := ![chart 0]
  distinct := Function.injective_of_subsingleton _
  positive k := by
    fin_cases k
    exact chart_positive (by rw [SpinOne.radius_zero]; norm_num)

theorem append_one {α : Type} (f : Fin n → α) (p : α) :
    Fin.append f ![p] = Fin.cons p f ∘ (finAddFlip.trans (finCongr (Nat.add_comm 1 n))) := by
  funext k
  cases k using Fin.addCases with
  | left k =>
    have h : (finAddFlip.trans (finCongr (Nat.add_comm 1 n))) (Fin.castAdd 1 k) = k.succ :=
      Fin.ext (by simp)
    rw [Fin.append_left, Function.comp_apply, h, Fin.cons_succ]
  | right k =>
    fin_cases k
    have h : (finAddFlip.trans (finCongr (Nat.add_comm 1 n))) (Fin.natAdd n 0) = 0 :=
      Fin.ext (by simp)
    change Fin.append f ![p] (Fin.natAdd n 0) = _
    rw [Fin.append_right, Function.comp_apply]
    exact (congrArg (Fin.cons p f : Fin (n + 1) → α) h).symm

/-- The reading of an exterior word in the half-space. -/
theorem central_chart (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (i : Fin 3) (b : Word) :
    (b.poleScale Δ)⁻¹ * mirrored G (spinWord b)
        (centralWord ((QFTInfra.CFT.reflection (0 + axisTime)).mulVec (axis i))) =
      (b.scale Δ)⁻¹ * G (b.length + 1) (single_label i b.label) (Fin.cons 0 b.outer) := by
  let R := QFTInfra.CFT.reflection ((0 : Point 2) + axisTime)
  let X : Config 2 (b.length + 1) := Fin.append b.outer ![0]
  have hi : Function.Injective (Fin.cons 0 b.outer : Config 2 (b.length + 1)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => outer_nonzero (word_outer b) k hk, b.outer_distinct⟩
  have hX : Function.Injective X := by
    simp only [X]
    rw [append_one]
    exact hi.comp (Equiv.injective _)
  have hn (k : Fin (b.length + 1)) : X k + axisTime ≠ 0 := by
    cases k using Fin.addCases with
    | left k =>
      simp only [X, Fin.append_left]
      exact shift_ne (b.outside k).ne'
    | right k =>
      simp only [X, Fin.append_right]
      fin_cases k
      exact shift_ne (show radius (0 : Point 2) ≠ 1 by rw [SpinOne.radius_zero]; norm_num)
  have hch : chart ∘ X = Fin.append (frame.mulVec ∘ chart ∘ b.point) ![chart 0] := by
    funext k
    cases k using Fin.addCases with
    | left k =>
      simp only [X, Function.comp_apply, Fin.append_left]
      exact chart_mirror (b.nonzero k) (b.inside k)
    | right k =>
      simp only [X, Function.comp_apply, Fin.append_right]
      fin_cases k
      rfl
  have hw := chart_word hc (Fin.append (spin ∘ b.label) ![vector i]) hX hn
  have hlab : (fun k => ScalarCurrentKernel.transform (QFTInfra.CFT.reflection (X k + axisTime))
      (Fin.append (spin ∘ b.label) ![vector i] k)) =
      Fin.append (spin ∘ b.label) ![.inr ((), R.mulVec (axis i))] := by
    funext k
    cases k using Fin.addCases with
    | left k => simp only [Fin.append_left]; rfl
    | right k =>
      simp only [X, Fin.append_right]
      fin_cases k
      rfl
  have hfac : (∏ k, radius (X k + axisTime) ^ (2 * ScalarCurrentKernel.dimension (d := 2)
      (I := SpinVector) (A := Unit) (fun _ => Δ) (Fin.append (spin ∘ b.label) ![vector i] k))) =
      b.poleScale Δ / b.scale Δ := by
    rw [Fin.prod_univ_add, ← b.poleScale_outer Δ, Fin.prod_univ_one]
    simp only [X, Fin.append_left, Fin.append_right]
    change (∏ k, radius (b.outer k + axisTime) ^ (2 * Δ)) *
      radius (0 + axisTime) ^ (2 * ((2 : ℕ) : ℝ)) = _
    rw [zero_add, Stress.Insertion.Radial.radius_axisTime, Real.one_rpow, mul_one]
  have hre : G (b.length + 1) (Fin.append (spin ∘ b.label) ![vector i]) X =
      G (b.length + 1) (single_label i b.label) (Fin.cons 0 b.outer) := by
    have h := reindex_mixed hc.correlations.permutation (single_label i b.label) hi
      (finAddFlip.trans (finCongr (Nat.add_comm 1 b.length)))
    rw [single_label, ← append_one, ← append_one] at h
    exact h
  have hm : mirrored G (spinWord b) (centralWord (R.mulVec (axis i))) =
      G (b.length + 1) (Fin.append (spin ∘ b.label) ![.inr ((), R.mulVec (axis i))]) (chart ∘ X) := by
    rw [hch]
    rfl
  rw [hlab, hfac, hre] at hw
  change (b.poleScale Δ)⁻¹ * mirrored G (spinWord b) (centralWord (R.mulVec (axis i))) = _
  rw [hm, hw]
  have h₁ := (b.poleScale_pos Δ).ne'
  field_simp

/-- A vector whose readings scale with dimension two has energy two. -/
theorem mode_of_scaling (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ) {J : (n : ℕ) → (Fin n → Fin 2) → Config 2 n → ℝ}
    {v : Magnetic K Δ} (hv : ∀ n l y, y ∈ Outer n → ⟪v, outside K Δ l y⟫ = J n l y)
    (hs : ∀ n l y, y ∈ Outer n → ∀ s, UnitRadius s →
      J n l (s⁻¹ • y) = s ^ (2 + n * Δ) * J n l y) : Mode (magneticExtension K) Δ 2 v := by
  intro s hu
  refine inner_vector_ext fun b => ?_
  have hy := word_outer b
  have hp : (s ^ (-Δ)) ^ b.length * s ^ (2 + b.length * Δ) = s ^ (2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hu.1.le, ← Real.rpow_add hu.1]
    congr 1
    ring
  rw [flow_symm hc hb hu, vector_outer, map_smul, flow_outside hc hb hu b.label hy,
    real_inner_smul_right, real_inner_smul_right, hv _ _ _ (outer_scale hy hu), hs _ _ _ hy s hu,
    real_inner_smul_left, real_inner_smul_right, hv _ _ _ hy, ← hp]
  ring

/-- The radial vector of a component of a conformal mixed kernel. -/
theorem mixed_vector (hk : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)
    (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (spin ∘ l) x = K n l x)
    (hs : ∀ n (l : Fin n → Fin 2) (y : Config 2 n), y ∈ Outer n → ∀ s, UnitRadius s →
      G (n + 1) (single_label i l) (Fin.cons 0 (s⁻¹ • y)) =
        s ^ (2 + n * Δ) * G (n + 1) (single_label i l) (Fin.cons 0 y)) :
    ∃ v : Magnetic K Δ, Mode (magneticExtension K) Δ 2 v ∧
      ∀ (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n), y ∈ Outer n →
        ⟪v, outside K Δ l y⟫ = G (n + 1) (single_label i l) (Fin.cons 0 y) := by
  let w := centralWord ((QFTInfra.CFT.reflection (0 + axisTime)).mulVec (axis i))
  let Λ (b : Word) : ℝ := (b.scale Δ)⁻¹ * G (b.length + 1) (single_label i b.label) (Fin.cons 0 b.outer)
  have hbound (f : Word →₀ ℝ) : |f.sum fun b c => c * Λ b| ≤
      Real.sqrt (mirrored G w w) * ‖Stress.Insertion.Radial.lift (magneticExtension K) Δ f‖ := by
    let N := ‖Stress.Insertion.Radial.lift (magneticExtension K) Δ f‖
    let e (b : f.support) : ℝ := f b * (b.val.poleScale Δ)⁻¹
    have hs (F : Word → ℝ) : (∑ b : f.support, F b.val) = ∑ b ∈ f.support, F b :=
      Finset.sum_coe_sort f.support F
    have hN : (∑ b, ∑ b', e b * e b' * mirrored G (spinWord b.val) (spinWord b'.val)) = N ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Stress.Insertion.Radial.inner_lift]
      change _ = ∑ b ∈ f.support, ∑ b' ∈ f.support,
        f b * f b' * Stress.Insertion.Radial.kernel (magneticExtension K) Δ b b'
      rw [← hs fun b => ∑ b' ∈ f.support,
        f b * f b' * Stress.Insertion.Radial.kernel (magneticExtension K) Δ b b']
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hs fun b' => f b.val * f b' *
        Stress.Insertion.Radial.kernel (magneticExtension K) Δ b.val b']
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [spinWord_pairing hk hG]
      have h₁ := (b.val.poleScale_pos Δ).ne'
      have h₂ := (b'.val.poleScale_pos Δ).ne'
      simp only [e]
      field_simp
    have hq := mirrored_sq_le hc (fun b : f.support => spinWord b.val) e w
    rw [hN] at hq
    have he : (f.sum fun b c => c * Λ b) = ∑ b, e b * mirrored G (spinWord b.val) w := by
      rw [Finsupp.sum, ← hs fun b => f b * Λ b]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Λ]
      rw [← central_chart hc i b.val, mul_assoc]
    rw [he, mul_comm]
    refine (Real.abs_le_sqrt hq).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨v, hv⟩ := represent (G := magneticExtension K) (Δ := Δ) Λ hbound
  have hr (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n) (hy : y ∈ Outer n) :
      ⟪v, outside K Δ l y⟫ = G (n + 1) (single_label i l) (Fin.cons 0 y) := by
    let b := external l hy.1 hy.2
    have ho : b.outer = y := Stress.Insertion.Radial.external_outer l hy.1 hy.2
    rw [Stress.Shear.Positive.outside_eq K Δ l hy.1 hy.2, real_inner_smul_right, hv b]
    simp only [Λ]
    rw [mul_inv_cancel_left₀ (b.scale_pos Δ).ne', ho]
    rfl
  exact ⟨v, mode_of_scaling hk hb hr hs, hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
