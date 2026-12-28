module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Finite regional observations on a coupling -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Coupling

open MeasureTheory Filter
open Critical QFTInfra.Foundation
open Cell (read Row)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {F : ℕ → Ξ → Field 2} {G : Ξ → Field 2} {μ : FieldLaw 2} {b : ℕ → Cut}
    {D : Set (Point 2)}

theorem extract (hG : Measurable G) (hlaw : ρ.map G = μ.toMeasure)
    (hb : Block.Generates D μ b)
    (ht : ∀ i, TendstoInMeasure ρ (fun n ξ => F n ξ (b i).test)
      atTop (fun ξ => G ξ (b i).test)) (j : ℕ) :
    ∃ v : ℕ → ℕ, StrictMono v ∧
      ∀ᵐ ξ ∂ρ, ∀ᶠ n in atTop, read b j (F (v n) ξ) = read b j (G ξ) := by
  induction j with
  | zero =>
    exact ⟨id,strictMono_id,.of_forall fun _ => .of_forall fun _ => funext (fun i => Fin.elim0 i)⟩
  | succ j ih =>
    have havoid : ∀ᵐ ω ∂ρ.map G, ω (b j).test ≠ (b j).level := by
      rw [hlaw,ae_iff]
      simpa only [not_not] using (hb.1 j).2
    obtain ⟨u,hu,hu'⟩ := ih
    obtain ⟨v,hv,hv'⟩ := ((ht j).comp hu.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨u ∘ v,hu.comp hv,?_⟩
    filter_upwards [hu',hv',ae_of_ae_map hG.aemeasurable havoid] with ξ hξ hξ' hx
    have hj := Strong.Coupling.bit (X := fun n => F (u (v n)) ξ) hx hξ'
    filter_upwards [hv.tendsto_atTop.eventually hξ,hj] with n hn hn'
    funext i
    change bits b (F (u (v n)) ξ) i.val = bits b (G ξ) i.val
    rcases (Nat.lt_succ_iff.mp i.isLt).eq_or_lt with hi|hi
    · rw [hi]
      exact hn'
    exact congrFun hn ⟨i.val,hi⟩

open Strong.Coupling (row_measurable row_bound)

theorem row_of_tests [IsProbabilityMeasure ρ] (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hlaw : ρ.map G = μ.toMeasure) (hb : Block.Generates D μ b)
    (ht : ∀ i, TendstoInMeasure ρ (fun n ξ => F n ξ (b i).test)
      atTop (fun ξ => G ξ (b i).test)) (j : ℕ) (u : Row j → ℝ) :
    Tendsto (fun n => ∫ ξ, (u (read b j (F n ξ)) - u (read b j (G ξ)))^2 ∂ρ)
      atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨v,_,hv⟩ := extract (F := fun n => F (s n)) hG hlaw hb (fun i => (ht i).comp hs) j
  let E (n : ℕ) (ξ : Ξ) := (u (read b j (F (s (v n)) ξ)) - u (read b j (G ξ)))^2
  have hE (n) : Measurable (E n) :=
    ((row_measurable b j u (hF _)).sub (row_measurable b j u hG)).pow_const 2
  let R := ∑ r, ‖u r‖
  have hbound (n ξ) : ‖E n ξ‖ ≤ (R+R)^2 := by
    unfold E
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
      (add_le_add (row_bound u _) (row_bound u _))) _
  have hz : ∀ᵐ ξ ∂ρ, Tendsto (fun n => E n ξ) atTop (𝓝 0) := by
    filter_upwards [hv] with ξ hξ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hξ] with n hn
    simp [E,hn]
  have h := tendsto_integral_of_dominated_convergence (F := E) (f := fun _ => 0)
    (fun _ => (R+R)^2) (fun n => (hE n).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall (hbound n)) hz
  rw [integral_zero] at h
  exact ⟨v,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Coupling
end
