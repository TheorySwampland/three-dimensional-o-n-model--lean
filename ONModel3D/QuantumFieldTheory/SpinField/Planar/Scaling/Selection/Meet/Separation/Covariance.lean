module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Compare
import Mathlib.Tactic.GCongr

/-! Spatial estimate on the true joint law with the entire output
conditioned on. The remote test need not be bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation

open MeasureTheory Filter NonGaussian Stress.Fixed
open Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Gap.Report (Test)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem combine_rate {C D c d B : ℝ} {m n : ℕ}
    (hC : 0 < C) (hD : 0 < D) (hB : 0 ≤ B) (hm : m ≤ n) :
    C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-m))) * B +
        D * (1+(n:ℝ)) * Real.exp (-(d*((n:ℝ)-m))) * B ≤
      (C+D) * (1+(n:ℝ)) * Real.exp (-(min c d*((n:ℝ)-m))) * B := by
  have h : 0 ≤ (n:ℝ) - m := sub_nonneg.mpr (by exact_mod_cast hm)
  rw [add_mul,add_mul,add_mul]
  gcongr
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem covariance (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A H : Type} [Fintype A] [Fintype H] [MeasurableSpace A] [MeasurableSpace H]
        [StandardBorelSpace A] [StandardBorelSpace H] [Nonempty A] [Nonempty H]
        {q : Measure (Site → H)} [IsProbabilityMeasure q] {r k m n N : ℕ}
        {K : Site → Word H r → Law A} {B : ℝ} {f : Word H k → ℝ}
        {G : (Site → H) × (Site → A) → ℝ},
        k ≤ combine m r → m ≤ n → n ≤ N → (m+16 ≤ n → Visits ν q id K n δ) →
        Test f B → MemLp G 2 (pair K q) →
        Measurable[MeasurableSpace.comap (remote r n N) inferInstance] G →
        let μ := pair K q
        let F := f ∘ word k Prod.fst
        |(∫ x, F x * G x ∂μ) -
            ∫ x, (μ[F | MeasurableSpace.comap Prod.snd inferInstance]) x * G x ∂μ| ≤
          C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-m))) * B * Real.sqrt (∫ x, G x ^ 2 ∂μ) := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := prediction hν ht
  obtain ⟨ε,D,d,hε,hD,hd,h'⟩ := Tree.tail hν ht
  refine ⟨min δ ε,C+D,min c d,lt_min hδ hε,add_pos hC hD,lt_min hc hd,?_⟩
  intro A H _ _ _ _ _ _ _ _ q _ r k m n N K B f G hk hm hn hv hf hG hg μ F
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf.2 (Classical.arbitrary _))
  have htF : Test F B := hf.comp (word_measurable k measurable_fst)
  have hF : MemLp F 2 μ := MemLp.of_bound htF.1.aestronglyMeasurable B
    (.of_forall fun x => htF.2 x)
  have hu := h hk hm hn (fun hl => relax (hv hl) (min_le_left _ _)) hf
  have hw := h' hk hm measurable_fst measurable_snd (linked_pair K q)
    (fun hl => pair_visits K q (relax (hv hl) (min_le_right _ _))) hf
  refine (residual hF hG (measurable_remote r n N).comap_le hg ?_ ?_ hu hw).trans
    (mul_le_mul_of_nonneg_right (combine_rate hC hD hB hm) (Real.sqrt_nonneg _))
  · positivity
  · positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation
