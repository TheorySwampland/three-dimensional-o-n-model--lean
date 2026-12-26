module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair.Definition
import Mathlib.Tactic

/-! The expectation of the quadratic expense has a uniform bound
per side. No independence of the marked set and these readings
is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair

open MeasureTheory Finset
open Four.Stream
open Leaf (Side)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
  {G : Graph N V E} {m : ℕ} {Δ C K R τ a : ℝ} {t : E → ℝ}

theorem transfer {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A] {μ : Measure Ω}
    {ν : Measure A} {g : Ω → A} {f : A → ℝ} (hg : MeasurePreserving g μ ν)
    (hi : Integrable f ν) : (∫ z, f (g z) ∂μ) = ∫ x, f x ∂ν := by
  have hi' : Integrable f (μ.map g) := by rwa [hg.map_eq]
  rw [← integral_map hg.aemeasurable hi'.aestronglyMeasurable, hg.map_eq]

theorem entry_bound (h : Resample.Valid G t m Δ C R) (K : ℝ)
    (hr : ∀ e, Radial.Control G t m Δ e) (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β)
    (j : Fin m) (i : Side E) :
    Integrable (entry G t Δ j i) (Resample.joint G t m Δ C K R) ∧
      (∫ z, entry G t Δ j i z ∂Resample.joint G t m Δ C K R) ≤ moment N G.β := by
  obtain ⟨hu,bu⟩ := Old.bound G t i (hr _) hm j
  obtain ⟨hv,bv⟩ := Fresh.spin_log h K (Leaf.corner G.u G.v i)
  obtain ⟨hw,bw⟩ := Fresh.center_log h K i.1
  have hx := (h.first K).integrable_comp_of_integrable hu
  have he := transfer (h.first K) hu
  have hxy := hx.fun_add hv
  simp only [Function.comp_def] at hx hxy
  refine ⟨hxy.fun_add hw,?_⟩
  rw [moment, two_mul, ← add_assoc]
  unfold entry
  rw [integral_add hxy hw, integral_add hx hv, he]
  exact add_le_add (add_le_add bu bv) bw

theorem energy_bound (h : Resample.Valid G t m Δ C R) (K : ℝ)
    (hr : ∀ e, Radial.Control G t m Δ e) (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β)
    (j : Fin m) :
    Integrable (energy G t Δ j) (Resample.joint G t m Δ C K R) ∧
      (∫ z, energy G t Δ j z ∂Resample.joint G t m Δ C K R) ≤
        Fintype.card (Side E) * moment N G.β := by
  have hi (i : Side E) (_ : i ∈ univ) := (entry_bound h K hr hm j i).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold energy
  rw [integral_finsetSum _ hi, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => (entry_bound h K hr hm j i).2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair
end
