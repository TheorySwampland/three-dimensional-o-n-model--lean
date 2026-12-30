module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A finite word read after fixed depth converges on the coupling of
the fields, allowing a varying deterministic magnetic unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint

open Critical Reference MeasureTheory Filter
open Recovery.Separation.Transfer (Square)
open Selection.Letter.Packet.Field (probability)
open Selection.Letter.Packet.Field.Push (probability_abs measurable_probability)
open scoped Topology Classical

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {F : ℕ → Ξ → Field 2}
    {G : Ξ → Field 2}

private theorem extract {I : Type} (f : I → SpinTest 2)
    (h : ∀ i, TendstoInMeasure ρ (fun n ξ => F n ξ (f i)) atTop (fun ξ => G ξ (f i)))
    (s : Finset I) : ∃ v : ℕ → ℕ, Tendsto v atTop atTop ∧ ∀ᵐ ξ ∂ρ, ∀ i ∈ s,
      Tendsto (fun n => F (v n) ξ (f i)) atTop (𝓝 (G ξ (f i))) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id,tendsto_id,.of_forall fun _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨u,hu,h₁⟩ := ih
    obtain ⟨v,hv,h₂⟩ := ((h i).comp hu).exists_seq_tendsto_ae
    refine ⟨u ∘ v,hu.comp hv.tendsto_atTop,?_⟩
    filter_upwards [h₁,h₂] with ξ h₁ h₂ j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact h₂
    exact (h₁ j hj).comp hv.tendsto_atTop

variable [IsProbabilityMeasure ρ] {A : Type} [Fintype A] {U : Reader A}

theorem FiniteReader.square (h : FiniteReader U) (S : Finset Site) (y : ↥S → A)
    (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hl : ∀ f : SpinTest 2, TendstoInMeasure ρ (fun n ξ => F n ξ f) atTop (fun ξ => G ξ f))
    {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 b)) :
    Square ρ (fun n ξ => probability U S y (a n • F n ξ)) (fun ξ => probability U S y (b • G ξ)) := by
  let Q := probability U S y
  have hb (ω) : ‖Q ω‖ ≤ 1 := probability_abs U S y ω
  have hm := measurable_probability U S y
  have hi (x : ℝ) {X : Ξ → Field 2} (hx : Measurable X) : MemLp (fun ξ => Q (x • X ξ)) 2 ρ :=
    MemLp.of_bound (hm.comp ((continuous_const_smul x).measurable.comp hx)).aestronglyMeasurable
      1 (.of_forall fun _ => hb _)
  refine ⟨hi b hG,fun n => hi _ (hF n),tendsto_of_subseq_tendsto fun u hu => ?_⟩
  obtain ⟨I,hI,f,P,hP,hword⟩ := h.word S y
  obtain ⟨v,hj,hv⟩ := extract (F := fun n => F (u n)) f (fun i => (hl (f i)).comp hu) Finset.univ
  let E (n : ℕ) (ξ : Ξ) := (Q (a (u (v n)) • F (u (v n)) ξ) - Q (b • G ξ))^2
  have hzero : ∀ᵐ ξ ∂ρ, Tendsto (fun n => E n ξ) atTop (𝓝 0) := by
    filter_upwards [hv] with ξ hξ
    have he : Tendsto (fun n => Q (a (u (v n)) • F (u (v n)) ξ)) atTop (𝓝 (Q (b • G ξ))) := by
      unfold Q
      simp only [hword]
      refine (hP.tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
      exact (ha.comp (hu.comp hj)).mul (hξ i (Finset.mem_univ _))
    simpa only [E,sub_self,zero_pow (by decide : 2 ≠ 0)] using
      ((he.sub (tendsto_const_nhds (x := Q (b • G ξ)))).pow 2)
  have hbound (n : ℕ) (ξ : Ξ) : ‖E n ξ‖ ≤ ((1:ℝ)+1)^2 := by
    unfold E
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (hb _) (hb _))) _
  have hE (n : ℕ) : Measurable (E n) :=
    ((hm.comp ((continuous_const_smul _).measurable.comp (hF _))).sub
      (hm.comp ((continuous_const_smul _).measurable.comp hG))).pow_const 2
  have ht := tendsto_integral_of_dominated_convergence (F := E) (f := fun _ => 0)
    (fun _ => ((1:ℝ)+1)^2) (fun n => (hE n).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall (hbound n)) hzero
  rw [integral_zero] at ht
  exact ⟨v,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint
