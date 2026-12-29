module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Limit

/-! Exponential conditional separation of initial letters given an
inner terminal word. The outer initial word may have arbitrary size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation

open MeasureTheory Filter
open NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (error)
open Recovery Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)

theorem separation {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A H : Type} [Fintype A] [Fintype H] [MeasurableSpace A] [MeasurableSpace H]
        [StandardBorelSpace A] [StandardBorelSpace H] [Nonempty A] [Nonempty H]
        {q : Measure (Site → H)} [IsProbabilityMeasure q]
        {r k m n N : ℕ} {K : Site → Word H r → Law A},
        k ≤ combine m r → m ≤ n → n ≤ N → (m+16 ≤ n → Visits ν q id K n δ) →
        error (pair K q) (word k Prod.fst) (remote r n N) (word n Prod.snd) ≤
          C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m))) := by
  obtain ⟨ε,C,hε,hC,hc⟩ := Probe.uniform
  obtain ⟨δ,hδ,hd⟩ := Letter.data hν ht hε
  refine ⟨δ,prefactor C,rate,hδ,prefactor_pos hC,rate_pos,?_⟩
  intro A H _ _ _ _ _ _ _ _ q _ r k m n N K hk hm hn hv
  rcases lt_or_ge n (m+16) with hs | hl
  · exact (error_le_one _ _ _ (word_measurable n measurable_snd)).trans (short hC hs)
  obtain ⟨c,L,Q,hq,hs⟩ := hv hl N hn
  let μ' (i : ℕ) := sample (one (Q i) r K) (root hk) N n ν
  have : ∀ i, IsProbabilityMeasure (μ' i) := fun _ => sample_probability ..
  refine finite_limit (μ' := μ') (x' := fun _ p => p.2.1) (z' := fun _ p => p.2.2)
    (R' := fun _ => Prod.fst) (word_measurable k measurable_fst) (measurable_remote r n N)
    (word_measurable n measurable_snd)
    (fun _ => ⟨measurable_snd.fst,measurable_snd.snd,measurable_fst⟩) ?_ ?_
  · intro p
    simp only [observed,show (fun a : Word A n × Word H k × Word A n ×
        Outside (Word H r) n N => (a.1,a.2.1,a.2.2)) = id from rfl,Measure.map_id]
    exact limit K q ν Q hm hn hk hq p
  · filter_upwards [hs] with i hi
    apply estimate (m := m) (n := n) hε hC hc measurable_snd.fst measurable_snd.snd measurable_fst
    apply hd measurable_snd.fst measurable_snd.snd measurable_fst
    intro _
    exact ⟨model (one (Q i) r K) (root hk) N ν hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation
