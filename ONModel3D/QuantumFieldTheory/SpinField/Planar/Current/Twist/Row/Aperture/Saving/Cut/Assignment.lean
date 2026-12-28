module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Exit

/-! A fixed assignment of two tails, with a reading that can inspect
the clock at each separate exit. Pull both tail sums through the
two integrations before joining the words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Amplitude (before rest)
open scoped ENNReal Classical

abbrev Joint (I : Type) := (I → ℝ) → Reading I

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {K : List I → List I → Joint I}

def full (a b : I × I) (J : Cost I) :=
  ∑' u, ∑' v, J u v * (bare g a.1 b.1 u * bare g a.2 b.2 v)

def outlet (a b : I × I) (K : List I → List I → Joint I) : Joint I :=
  fun r s => full g a b (fun u v => K u v r s) / Z g s

def partsCost (u v : List I) (G : Joint I) :=
  integrate u fun r => integrate v (G r) r

def integratePair (D : I → Prop) (K : List I → List I → Joint I) (p : I → ℝ) : Cost I :=
  fun u v => partsCost (before D u) (before D v) (K (rest D u) (rest D v)) p

omit [Fintype I] in
theorem measurable_parts (u v : List I) {G : Joint I}
    (hG : Measurable (Function.uncurry G)) : Measurable (partsCost u v G) :=
  measurable_integrate _ (measurable_integrate' v (F := G) hG measurable_id)

theorem measurable_outlet (a b : I × I)
    (hk : ∀ u v, Measurable (Function.uncurry (K u v))) :
    Measurable (Function.uncurry (outlet g a b K)) :=
  (Measurable.tsum fun u => Measurable.tsum fun v =>
    (hk u v).mul_const _).div ((measurable_Z g).comp measurable_snd)

omit [Fintype I] in
private theorem parts_scale (u v : List I) {G : Joint I}
    (hG : Measurable (Function.uncurry G)) (c : ℝ≥0∞) (p : I → ℝ) :
    partsCost u v (fun r s => G r s * c) p = partsCost u v G p * c := by
  have he (r : I → ℝ) : integrate v (fun s => G r s * c) r = c * integrate v (G r) r := by
    simp_rw [mul_comm _ c]
    exact integrate_smul v (hG.comp measurable_prodMk_left) _ _
  simp only [partsCost,he]
  rw [integrate_smul u (F := fun r => integrate v (G r) r) (measurable_integrate' v (F := G) hG measurable_id),mul_comm]

omit [Fintype I] in
private theorem parts_sum {A : Type} [Countable A] (u v : List I) {G : A → Joint I}
    (hG : ∀ a, Measurable (Function.uncurry (G a))) (p : I → ℝ) :
    partsCost u v (fun r s => ∑' a, G a r s) p = ∑' a, partsCost u v (G a) p := by
  have he (r : I → ℝ) : integrate v (fun s => ∑' a, G a r s) r =
      ∑' a, integrate v (G a r) r :=
    integrate_sum v (f := fun a => G a r) (fun a => (hG a).comp measurable_prodMk_left) _
  simp only [partsCost,he]
  exact integrate_sum u (f := fun a r => integrate v (G a r) r)
    (fun a => measurable_integrate' v (F := G a) (hG a) measurable_id) _

theorem parts_full (a b : I × I) (u v : List I)
    (hk : ∀ i j, Measurable (Function.uncurry (K i j))) (p : I → ℝ) :
    partsCost u v (fun r s => full g a b (fun i j => K i j r s)) p =
      full g a b (fun i j => partsCost u v (K i j) p) := by
  let J (i j : List I) (r s : I → ℝ) :=
    K i j r s * (bare g a.1 b.1 i * bare g a.2 b.2 j)
  have hm (i j) : Measurable (Function.uncurry (J i j)) := (hk i j).mul_const _
  unfold full
  rw [parts_sum u v (G := fun i r s => ∑' j, J i j r s) (fun i => Measurable.tsum (hm i))]
  refine tsum_congr fun i => ?_
  rw [parts_sum u v (hm i)]
  exact tsum_congr fun j => parts_scale u v (hk i j) _ p

theorem assign {D : I → Prop} (a : I × I) {b : I × I} (hb : Out D b)
    (hk : ∀ i j, Measurable (Function.uncurry (K i j))) (p : I → ℝ) :
    full g a b (integratePair D K p) =
      Z g p * two g D a p (fun z => outlet g z b K) := by
  have he (z : I × I) (r : I → ℝ) :
      Z g * outlet g z b K r = fun s => full g z b (fun i j => K i j r s) := by
    funext s
    exact ENNReal.mul_div_cancel (Z_pos g s).ne' (Z_top g s)
  rw [full,split_words g (a := a) hb,two_raw g D a p
    (F := fun z => outlet g z b K) (fun z => measurable_outlet g z b hk)]
  refine tsum_congr fun e => tsum_congr fun d => ?_
  simp only [he]
  change _ = _ * partsCost e.1 d.1 (fun r s => full g (e.2,d.2) b (fun i j => K i j r s)) p
  rw [parts_full g _ _ _ _ hk,full,← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  by_cases h₁ : Cut.prefix g D a.1 e.2 e.1 = 0
  · simp [h₁]
  by_cases h₂ : Cut.prefix g D a.2 d.2 d.1 = 0
  · simp [h₂]
  by_cases h₃ : bare g e.2 b.1 i = 0
  · simp [h₃]
  by_cases h₄ : bare g d.2 b.2 j = 0
  · simp [h₄]
  obtain ⟨h₅,h₆⟩ := parts_of_nonzero g h₁ h₃
  obtain ⟨h₇,h₈⟩ := parts_of_nonzero g h₂ h₄
  unfold integratePair before rest
  rw [h₅,h₆,h₇,h₈,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut
end
