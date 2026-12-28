module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
import Mathlib.Topology.ContinuousMap.Compact

/-! A Borel function of two configurations that reads only the
specified sets is measurable for the product of the two restricted
sigma algebras. Rescaling then gives the density identity for all
continuous nonnegative tests, without prescribing a common bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall

open MeasureTheory StatisticalMechanics
open Cell (information)
local notation "Ω" => SpinConfiguration 2

variable {F : Ω × Ω → ℝ} {A B : Set Site}

theorem measurable_pair (hF : Measurable F)
    (ha : ∀ τ, DependsOn (fun σ => F (σ,τ)) A)
    (hb : ∀ σ, DependsOn (fun τ => F (σ,τ)) B) :
    Measurable[(information A).prod (information B)] F := by
  classical
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw 2)
  let fill (U : Set Site) (σ : Ω) (i : Site) := if i ∈ U then σ i else s
  have hm (U : Set Site) : Measurable[information U] (fill U) := by
    refine Cell.measurable_local (Measurable.of_eval fun i => ?_) ?_
    · by_cases hi : i ∈ U
      · simp only [fill,ite_eq_left hi]
        exact measurable_pi_apply _
      simp only [fill,ite_eq_right hi]
      exact measurable_const
    intro σ τ he
    funext i
    by_cases hi : i ∈ U
    · simp only [fill,ite_eq_left hi,he i hi]
    simp only [fill,ite_eq_right hi]
  have he : F = F ∘ Prod.map (fill A) (fill B) := by
    funext q
    exact (ha q.2 (x := q.1) (y := fill A q.1) (fun i hi => (ite_eq_left hi).symm)).trans
      (hb (fill A q.1) (x := q.2) (y := fill B q.2) (fun i hi => (ite_eq_left hi).symm))
  rw [he]
  exact hF.comp ((hm A).prodMap (hm B))

variable {ν : ProbabilityMeasure Ω} {K : Ω × Ω → ℝ}

theorem integral_of_bound (h : Joint ν.toMeasure (information A) (information B) K)
    (hc : Continuous F) (hn : ∀ q, 0 ≤ F q)
    (ha : ∀ τ, DependsOn (fun σ => F (σ,τ)) A)
    (hb : ∀ σ, DependsOn (fun τ => F (σ,τ)) B) :
    (∫ σ, F (σ,σ) ∂ν.toMeasure) = ∫ q, K q * F q ∂ν.toMeasure.prod ν.toMeasure := by
  let W : C(Ω × Ω, ℝ) := ⟨F,hc⟩
  let M := ‖W‖ + 1
  have hm : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hw (q) : F q / M ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (hn q) hm.le,(div_le_one hm).mpr ?_⟩
    exact (le_abs_self _).trans ((W.norm_coe_le_norm q).trans (le_add_of_nonneg_right zero_le_one))
  have hh := h.test (fun q => F q / M) ((measurable_pair hc.measurable ha hb).div_const M) hw
  simp only [← mul_div_assoc,integral_div] at hh
  exact (div_left_inj₀ hm.ne').mp hh

theorem integral {A D : Finset Site}
    (h : Joint ν.toMeasure (information (A : Set Site)) (information (D : Set Site)ᶜ) K)
    (hc : Continuous F) (hn : ∀ q, 0 ≤ F q)
    (ha : ∀ τ, DependsOn (fun σ => F (σ,τ)) (A : Set Site))
    (hb : ∀ σ, DependsOn (fun τ => F (σ,τ)) ((neighborhood D \ D : Finset Site) : Set Site)) :
    (∫ σ, F (σ,σ) ∂ν.toMeasure) = ∫ q, K q * F q ∂ν.toMeasure.prod ν.toMeasure :=
  integral_of_bound h hc hn ha (fun σ => (hb σ).mono fun _ hi => (Finset.mem_sdiff.mp hi).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall
