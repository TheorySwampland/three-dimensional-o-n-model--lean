module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Combine.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Approximation
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! In the weighted law of the two records, a common combination
approximates all rows through finite sums of bounded products. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

variable {I Ω A B : Type*} [Fintype I]
  [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure Ω} [IsFiniteMeasure μ] {π : Ω → A × B}

theorem combine_ratio_products (g : I → Ω → ℂ) (hg : ∀ i, Measurable (g i))
    (hg₂ : ∀ i, MemLp (g i) 2 μ) (hπ : Measurable π)
    (L : I → I → A × B → ℂ) (hL : ∀ i j, Measurable (L i j))
    (hcross : ∀ i j, L i j ∘ π =ᵐ[μ] fun x => conj (g i x) * g j x) :
    ∃ c : I → ℂ, ∀ i {ε : ℝ}, 0 < ε →
      ∃ (n : ℕ) (u : Fin n → A → ℂ) (v : Fin n → B → ℂ),
        (∀ k, Measurable (u k) ∧ ∃ C : ℝ, ∀ a, ‖u k a‖ ≤ C) ∧
        (∀ k, Measurable (v k) ∧ ∃ C : ℝ, ∀ b, ‖v k b‖ ≤ C) ∧
        eLpNorm (fun x => g i x -
          (∑ k, u k (π x).1 * v k (π x).2) * combine c g x) 2 μ < ENNReal.ofReal ε := by
  have hLm (i j : I) : Measurable[MeasurableSpace.comap π inferInstance] (L i j ∘ π) :=
    (hL i j).comp (comap_measurable π)
  obtain ⟨c,r,hw,hr,hr₂,hrg⟩ := combine_ratio_memLp g hg hg₂ hπ.comap_le
    (fun i j => L i j ∘ π) hLm hcross
  let w := squareWeight μ (combine c g)
  let _ : IsFiniteMeasure w := hw
  let q := w.map π
  let _ : IsFiniteMeasure q := w.isFiniteMeasure_map π
  refine ⟨c,fun i ε hε => ?_⟩
  obtain ⟨R,hR,hrR⟩ := (hr i).exists_eq_measurable_comp
  have hRq : MemLp R 2 q := (memLp_map_measure_iff hR.aestronglyMeasurable hπ.aemeasurable).mpr
    (hrR ▸ hr₂ i)
  obtain ⟨n,u,v,hu,hv,happ⟩ := approximate q hRq hε
  let s (p : A × B) := ∑ k, u k p.1 * v k p.2
  let d := r i - s ∘ π
  have hs : Measurable s := Finset.measurable_fun_sum _ fun k _ =>
    ((hu k).1.comp measurable_fst).mul ((hv k).1.comp measurable_snd)
  have hd : Measurable d := ((hr i).mono hπ.comap_le le_rfl).sub (hs.comp hπ)
  have hnorm : eLpNorm (R - s) 2 q = eLpNorm d 2 w := by
    have hcomp : d = (R - s) ∘ π := by
      unfold d
      rw [hrR]
      rfl
    rw [hcomp]
    exact eLpNorm_map_measure (hR.sub hs).aestronglyMeasurable hπ.aemeasurable
  refine ⟨n,u,v,hu,hv,?_⟩
  change eLpNorm (fun x => g i x - s (π x) * combine c g x) 2 μ < ENNReal.ofReal ε
  have he : (fun x => g i x - s (π x) * combine c g x) =ᵐ[μ]
      fun x => d x * combine c g x := by
    filter_upwards [hrg i] with x hx
    change g i x = r i x * combine c g x at hx
    change g i x - s (π x) * combine c g x =
      (r i x - s (π x)) * combine c g x
    rw [hx, sub_mul]
  rw [eLpNorm_congr_ae he, ← squareWeight_eLpNorm (combine_measurable c hg) hd, ← hnorm]
  exact happ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm
end
