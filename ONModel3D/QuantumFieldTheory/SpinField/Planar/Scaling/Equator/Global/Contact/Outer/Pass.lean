module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Definition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The original filter includes a free ultrafilter and two successive
limits. Monotonicity of the resolvent permits a countable diagonal
selection before applying the one-sided integral comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Matrix MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Mutual
open scoped Matrix.Norms.L2Operator MatrixOrder Topology Kronecker

open TopologicalSpace

variable {κ : Type*} {l : Filter κ} {F : κ → ℝ → ℝ} {G d : ℝ → ℝ} {y : ℝ}

theorem scalar (hf : ∀ i, IntegrableOn (integrand (F i)) (Ioi 0))
    (ha : ∀ i, AntitoneOn (F i) (Ioi 0))
    (hg : ContinuousOn G (Ioi 0)) (hi : IntegrableOn (integrand G) (Ioi 0))
    (hd : IntegrableOn d (Ioi 0))
    (hb : ∀ᶠ i in l, ∀ t : ℝ, 0 < t → integrand (F i) t ≤ d t)
    (h : ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, F i t ≤ G t + ε)
    (hy : entropyIntegral G < y) : ∀ᶠ i in l, entropyIntegral (F i) < y := by
  by_contra hn
  have hbad : ∃ᶠ i in l, ¬entropyIntegral (F i) < y := not_eventually.mp hn
  let z := denseSeq ℝ
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsel (n : ℕ) : ∃ i, (¬entropyIntegral (F i) < y) ∧
      (∀ t : ℝ, 0 < t → integrand (F i) t ≤ d t) ∧
      ∀ j ∈ Finset.range n, 0 < z j → F i (z j) ≤ G (z j) + δ n := by
    apply Frequently.exists
    refine hbad.and_eventually (hb.and ((eventually_all_finset _).mpr ?_))
    intro j _
    by_cases hj : 0 < z j
    · exact (h _ hj _ (hp n)).mono fun _ hu _ => hu
    exact .of_forall fun _ h₀ => False.elim (hj h₀)
  choose v hv hw he using hsel
  have hpt (t : ℝ) (ht' : 0 < t) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in atTop, integrand (F (v n)) t < integrand G t + η := by
    have h₁ : ∀ᶠ u in 𝓝 t, G u < G t + η/2 :=
      (hg.continuousAt (Ioi_mem_nhds ht')).eventually_lt_const
        (lt_add_of_pos_right _ (half_pos hη))
    obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h₁
    obtain ⟨j,hj⟩ := (denseRange_denseSeq ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (max_lt hab.1 ht'))
    change z j ∈ Ioo (max a 0) t at hj
    obtain ⟨h₂,h₃⟩ := max_lt_iff.mp hj.1
    have h₄ : G (z j) < G t + η/2 := hsub ⟨h₂,hj.2.trans hab.2⟩
    filter_upwards [eventually_gt_atTop j,ht.eventually_lt_const (half_pos hη)] with n hn hn'
    have h₅ := ha (v n) (show z j ∈ Ioi 0 from h₃) ht' hj.2.le
    unfold integrand
    linarith only [h₄,h₅,he n j (Finset.mem_range.mpr hn) h₃,hn']
  obtain ⟨n,hn⟩ := (eventually_integral_le (fun n => hf (v n)) hi hd hw hpt
    (half_pos (sub_pos.mpr hy))).exists
  apply hv n
  change entropyIntegral (F (v n)) ≤ entropyIntegral G + (y - entropyIntegral G)/2 at hn
  linarith only [hn,hy]

theorem decreasing {α : Type*} [Fintype α] [DecidableEq α] {ρ σ : Matrix α α ℝ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) : AntitoneOn (value ρ σ) (Ioi 0) := by
  intro t ht s _ h
  apply ciSup_le
  intro X
  apply le_trans _ (objective_le_value hρ hσ ht X)
  unfold objective
  exact sub_le_sub le_rfl (add_le_add (mul_le_mul_of_nonneg_right h
    (domainPair_nonneg hρ X)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
