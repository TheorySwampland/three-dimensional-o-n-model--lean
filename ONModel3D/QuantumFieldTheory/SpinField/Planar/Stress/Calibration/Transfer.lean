module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Replacement
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word

/-!
# Transfer of a single moving slot

At disjoint physical centers a vanishing prediction of the difference
of two head readings makes the corresponding word difference vanish.
Neither of the two words is required to have a limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Reconstruction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {Δ B ε C H : ℝ} {D : Calibration} {n : ℕ} {a : ℕ → Spacing}
    {R : ℕ → ℕ+} {A : Tensor} {x : ℕ → Site} {y : ℕ → Fin n → Site}
    {p : Point 2} {q : Config 2 n} {u v : Slot}

private theorem allowed_cons (hu : Allowed D a u) (l : Fin n → Fin 2 ⊕ Tensor) :
    ∀ i, Allowed D a ((Fin.cons u (referenceSlot ∘ l) : Fin (n+1) → Slot) i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hu
  | succ j =>
    rw [Fin.cons_succ]
    exact allowed_referenceSlot D a (l j)

/-- A difference at the first slot with reference spectators. -/
theorem cons_sub_limit (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C)
    (hspin : SpinPrediction z) (ha : Vanishing a) (hw : BoxComparison ν a)
    (hx : Tendsto (fun k => position (a k) (x k)) atTop (𝓝 p))
    (hy : Tendsto (fun k => position (a k) ∘ y k) atTop (𝓝 q))
    (hinj : Function.Injective (Fin.cons p q)) (hu : Allowed D a u) (hv : Allowed D a v)
    (he : ∀ (r : ℕ → ℕ) (ρ : ℝ), 0 < ρ →
      Tendsto (fun k => (a k).val * (r k : ℝ)) atTop (𝓝 ρ) →
        Tendsto (fun k => prediction
          (reading Δ B z D (a k) k u - reading Δ B z D (a k) k v) (r k)) atTop (𝓝 0))
    (l : Fin n → Fin 2 ⊕ Tensor) :
    Tendsto (fun k =>
      word ν Δ B z D (a k) k (Fin.cons u (referenceSlot ∘ l)) (Fin.cons (x k) (y k)) -
      word ν Δ B z D (a k) k (Fin.cons v (referenceSlot ∘ l)) (Fin.cons (x k) (y k)))
      atTop (𝓝 0) := by
  let c : ℕ → Fin (n+1) → Site := fun k => Fin.cons (x k) (y k)
  have hc : Tendsto (fun k => position (a k) ∘ c k) atTop (𝓝 (Fin.cons p q)) := by
    simp only [c, Stencil.position_cons]
    exact Stencil.tendsto_cons hx hy
  obtain ⟨ρ, hρ, r, C', hC', hr, hb⟩ := hw _ c _ hinj hc
  let Z := fun k => reading Δ B z D (a k) k u - reading Δ B z D (a k) k v
  let F := fun k i => reading Δ B z D (a k) k (referenceSlot (l i))
  choose E _ hE using fun i => eventually_bounded_reference hD hε hf hspin ha hρ hr (l i)
  have ht := ((he r ρ hρ hr).mul_const (∏ i, E i)).const_mul C'
  rw [zero_mul, mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hb, eventually_all.mpr hE,
    eventually_reading_supported Δ B z ha (allowed_cons hu l) hρ hr,
    eventually_reading_supported Δ B z ha (allowed_cons hv l) hρ hr] with k hk hE' hu' hv'
  have hZ : ∀ i, IsBoundedObservable ((Fin.cons (Z k) (F k) : Fin (n+1) → Observable) i) := by
    intro i
    cases i using Fin.cases with
    | zero =>
      exact (reading_bounded Δ B z (a k) k hu).sub (reading_bounded Δ B z (a k) k hv)
    | succ i =>
      rw [Fin.cons_succ]
      exact reading_bounded Δ B z (a k) k (allowed_referenceSlot D a (l i))
  have hd : ∀ i, DependsOn ((Fin.cons (Z k) (F k) : Fin (n+1) → Observable) i) (box (r k) : Set Site) := by
    intro i
    cases i using Fin.cases with
    | zero => exact fun _ _ hh => congrArg₂ (· - ·) (hu' 0 hh) (hv' 0 hh)
    | succ i => simpa only [Fin.cons_succ, F, Function.comp_apply] using hu' i.succ
  have hh := hk _ hZ hd
  rw [Real.norm_eq_abs, word, word, ← integral_sub
    (integrable_word_product ν Δ B z (allowed_cons hu l) k (c k))
    (integrable_word_product ν Δ B z (allowed_cons hv l) k (c k))]
  simp only [c, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Z, F,
    Pi.sub_apply, sub_mul] at hh ⊢
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg _ _) (fun i _ => hE' i))
    (prediction_nonneg _ _)) hC'.le)

/-- Sending the lattice width to infinity with vanishing physical radius
changes the mixed word by a quantity tending to zero. -/
theorem grow_sub_reference (hν : IsFreeBoundaryState betaChi ν)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (hspin : SpinPrediction z) (hwall : WallComparison ν) (ha : Vanishing a)
    (hx : Tendsto (fun k => position (a k) (x k)) atTop (𝓝 p))
    (hy : Tendsto (fun k => position (a k) ∘ y k) atTop (𝓝 q))
    (hinj : Function.Injective (Fin.cons p q)) (hA : A.IsSymm) (hR : Fits D a (.growing R))
    (l : Fin n → Fin 2 ⊕ Tensor) :
    Tendsto (fun k =>
      word ν Δ B z D (a k) k (growSlot A R l) (Fin.cons (x k) (y k)) -
      word ν Δ B z D (a k) k (referenceSlot ∘ Fin.cons (.inr A) l) (Fin.cons (x k) (y k)))
      atTop (𝓝 0) := by
  have hu : Allowed D a (.tensor A (fun _ => .growing R)) := ⟨hA, fun _ => hR⟩
  rw [Fin.comp_cons]
  refine cons_sub_limit hD hε hf hspin ha (boxComparison hν hwall ha) hx hy hinj
    hu (allowed_referenceSlot D a (.inr A)) ?_ l
  intro r ρ hρ hr
  simpa only [coefficient, one_smul, label, continuumLabel] using
    hD.tendsto_reading_sub_reference hε hf hs ha hu hρ hr

end Reconstruction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
