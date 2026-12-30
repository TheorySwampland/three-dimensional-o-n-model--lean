module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Translate.Step
import Mathlib.Tactic.Ring

/-! The projection of a vector to the letters of a box is the posterior
mean. A common translation of spins and letters translates the vector. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert event measurable_event)
open Meet.Restart.Layer (translate event_translate)
open Stress.Fixed.Construction.Mesh.Root (Block.center)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor Word)
open Spin (joint cond letter)
open scoped Classical ENNReal ProbabilityTheory RealInnerProductSpace
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L n : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ}
    {H : (Site → A) → Ω → ℝ}

/-- The common translation by one cell. -/
@[expose] def carry (L : ℕ) (v : Site) (H : (Site → A) → Ω → ℝ) (w : Site → A) (σ : Ω) : ℝ :=
  H (Reference.shift v w) (StatisticalMechanics.shift (Block.center 0 L v) σ)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Local.carry {k : ℕ} (hH : Local n H) {v : Site} (hv : v ∈ box k) :
    Local (n+k) (Carrier.carry L v H) := by
  obtain ⟨B,hB⟩ := hH.bounded
  refine ⟨fun {w w'} hw => ?_,fun w => (hH.measurable _).comp (measurable_shift _),B,fun w σ => hB _ _⟩
  funext σ
  refine congrFun (hH.letters fun i hi => hw (v+i) ?_) _
  rw [Critical.mem_box_norm,Nat.cast_add,add_comm (n:ℝ)]
  exact (norm_add_le _ _).trans (add_le_add (Critical.mem_box_norm.mp hv) (Critical.mem_box_norm.mp hi))

namespace Reported

variable (h : Reported ν p P κ δ)
include h

theorem word_vector (hH : Local n H) (S : Finset Site) (x : ↥S → A) :
    ⟪(Hilbert.tests p).word S x,h.vector H⟫ =
      ∫ q in Prod.snd ⁻¹' event S x, lift H q ∂joint (reader P) ν := by
  rw [h.vector_eq hH,Spin.cond_word h.draw]
  exact integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp _))

theorem localize_vector (hH : Local n H) :
    (Hilbert.sample p h.entries_pos).localize (box n) (h.vector H) =
      (Hilbert.tests p).expand (box n) (mean P ν n H) := by
  rw [(Hilbert.sample p h.entries_pos).localize_apply]
  refine congrArg ((Hilbert.tests p).expand (box n)) (funext fun y => ?_)
  change (entries p (box n) y)⁻¹ * ⟪(Hilbert.tests p).word (box n) y,h.vector H⟫ = _
  obtain ⟨B,hB⟩ := hH.word_test
  let F (q : Word A n × Ω) := ({y} ×ˢ Set.univ : Set (Word A n × Ω)).indicator
    (fun q => H (extend q.1) q.2) q
  have hF : Test F B := by
    refine ⟨hB.1.indicator ((measurableSet_singleton y).prod MeasurableSet.univ),fun q => ?_⟩
    unfold F
    by_cases hq : q ∈ ({y} ×ˢ Set.univ : Set (Word A n × Ω))
    · rw [Set.indicator_of_mem hq]
      exact hB.2 q
    · rw [Set.indicator_of_notMem hq,abs_zero]
      exact (abs_nonneg _).trans (hB.2 q)
  have h₁ : (∫ q in Prod.snd ⁻¹' event (box n) y, lift H q ∂joint (reader P) ν) =
      ∫ q, F ((box n).restrict q.2,q.1) ∂joint (reader P) ν := by
    rw [← integral_indicator (measurable_snd (measurable_event (box n) y))]
    refine integral_congr_ae (.of_forall fun q => ?_)
    dsimp only [F]
    have he : q ∈ Prod.snd ⁻¹' event (box n) y ↔
        ((box n).restrict (π := fun _ => A) q.2,q.1) ∈ ({y} ×ˢ Set.univ : Set (Word A n × Ω)) := by
      simp [event]
    by_cases hq : q ∈ Prod.snd ⁻¹' event (box n) y
    · rw [Set.indicator_of_mem hq,Set.indicator_of_mem (he.mp hq)]
      exact (hH.eq_lift q).symm
    · rw [Set.indicator_of_notMem hq,Set.indicator_of_notMem (mt he.mpr hq)]
  have h₂ : (∫ q, F q ∂words p n ⊗ₘ P.posterior ν n) = entries p (box n) y * mean P ν n H y := by
    rw [Measure.integral_compProd (hF.integrable _),integral_fintype Integrable.of_finite]
    refine (Finset.sum_eq_single y (fun z _ hz => ?_) fun hn => (hn (Finset.mem_univ y)).elim).trans ?_
    · have h₀ (σ : Ω) : F (z,σ) = 0 := Set.indicator_of_notMem (fun hq => hz (Set.mem_prod.mp hq).1) _
      simp only [h₀,integral_zero,smul_zero]
    · have h₀ (σ : Ω) : F (y,σ) = H (extend y) σ :=
        Set.indicator_of_mem (Set.mem_prod.mpr ⟨rfl,trivial⟩) _
      simp only [h₀]
      rw [words_atom,smul_eq_mul]
      rfl
  rw [h.word_vector hH,h₁,h.integral hF,h₂,inv_mul_cancel_left₀ (h.entries_pos _ y).ne']

omit [Nonempty A] in
theorem joint_shift (hν : IsFreeBoundaryState betaChi ν) (v : Site) :
    MeasurePreserving (fun q : Ω × (Site → A) =>
      (StatisticalMechanics.shift (Block.center 0 L v) q.1,Reference.shift v q.2))
        (joint (reader P) ν) (joint (reader P) ν) := by
  let T := StatisticalMechanics.shift (N := 2) (Block.center 0 L v)
  have ht : MeasurePreserving T ν.toMeasure ν.toMeasure :=
    (Threshold.state_of_free hν).stationary (Block.center 0 L v)
  have hr (σ : Ω) (j : Site) : (reader P).read σ (v+j) = (reader P).read (T σ) j := by
    change P.read σ (v+j) = P.read (T σ) j
    rw [h.repeated σ (v+j),h.repeated (T σ) j]
    unfold T
    rw [Stiffness.Stem.shift_shift]
    simp only [Block.center,zero_add,smul_add]
  have he (σ : Ω) : ((reader P).given σ).map (Reference.shift v) = (reader P).given (T σ) := by
    have hp (j : Site) : IsProbabilityMeasure
        (UniqueCFT.Observation.finiteLaw ((reader P).read σ j).mass) :=
      UniqueCFT.Observation.finiteLaw_probability (fun a => (((reader P).read σ j).positive a).le)
        ((reader P).read σ j).total
    unfold Reference.Sensor.given Reference.shift
    rw [Measure.map_infinitePi_infinitePi_of_inj
      (P := fun j => UniqueCFT.Observation.finiteLaw ((reader P).read σ j).mass)
      (f := fun j => v+j) (fun _ _ h => add_left_cancel h)]
    simp only [hr]
  have hm : Measurable fun q : Ω × (Site → A) => (T q.1,Reference.shift v q.2) :=
    (ht.measurable.comp measurable_fst).prodMk ((Reference.measurable_shift v).comp measurable_snd)
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs,joint,Measure.compProd_apply (hm hs),Measure.compProd_apply hs,
    ← ht.lintegral_comp (Kernel.measurable_kernel_prodMk_left hs)]
  refine lintegral_congr fun σ => ?_
  change (reader P).given σ ((Reference.shift v) ⁻¹' (Prod.mk (T σ) ⁻¹' s)) =
    (reader P).given (T σ) (Prod.mk (T σ) ⁻¹' s)
  rw [← he,Measure.map_apply (Reference.measurable_shift v) (measurable_prodMk_left hs)]

theorem vector_carry (hν : IsFreeBoundaryState betaChi ν) (hh : Homogeneous p) (hH : Local n H)
    (v : Site) : h.vector (carry L v H) = translate hh v (h.vector H) := by
  obtain ⟨k,hk⟩ := (eventually_subset_box {v}).exists
  have hv : v ∈ box k := hk (Finset.mem_singleton_self v)
  refine Spin.word_ext h.entries_pos fun S x => ?_
  let S' := move (-v) S
  let x' := x ∘ (moveIndex (-v) S).symm
  have ht := h.joint_shift hν v
  rw [h.word_vector (hH.carry (L := L) hv)]
  refine Eq.trans ?_ ((L2.inner_indicatorConstLp_one (measurable_event S x) (measure_ne_top _ _)
    (translate hh v (h.vector H))).trans (event_translate hh v S x (h.vector H))).symm
  refine Eq.trans ?_ ((L2.inner_indicatorConstLp_one (measurable_event S' x')
    (measure_ne_top _ _) (h.vector H)).symm.trans (h.word_vector hH S' x')).symm
  have he : (Prod.snd ⁻¹' event S x : Set (Ω × (Site → A))) =
      (fun q : Ω × (Site → A) => (StatisticalMechanics.shift (Block.center 0 L v) q.1,
        Reference.shift v q.2)) ⁻¹' (Prod.snd ⁻¹' event S' x') := by
    ext q
    simp only [event,Set.mem_preimage,mem_cylinder,Set.mem_singleton_iff]
    have hz (i : ↥S) : Reference.shift v q.2 (moveIndex (-v) S i).val = q.2 i.val :=
      congrArg q.2 (add_neg_cancel_left v i.val)
    constructor
    · intro hq
      funext j
      obtain ⟨i,rfl⟩ := (moveIndex (-v) S).surjective j
      refine (hz i).trans ((congrFun hq i).trans ?_)
      exact (congrArg x ((moveIndex (-v) S).symm_apply_apply i)).symm
    · intro hq
      funext i
      refine (hz i).symm.trans ((congrFun hq (moveIndex (-v) S i)).trans ?_)
      exact congrArg x ((moveIndex (-v) S).symm_apply_apply i)
  obtain ⟨B,hB⟩ := hH.test
  rw [he]
  have hs : MeasurableSet (Prod.snd ⁻¹' event S' x' : Set (Ω × (Site → A))) :=
    measurable_snd (measurable_event S' x')
  refine Eq.trans ?_ ((setIntegral_map (g := fun q : Ω × (Site → A) =>
    (StatisticalMechanics.shift (Block.center 0 L v) q.1,Reference.shift v q.2)) hs
      (f := lift H) (μ := joint (reader P) ν) ?_ ht.measurable.aemeasurable).symm.trans ?_)
  · rfl
  · rw [ht.map_eq]
    exact hB.1.aestronglyMeasurable
  · rw [ht.map_eq]

end Reported

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
