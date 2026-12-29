module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Telescope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The logarithmic integral which reads only the letters inside its
region. It vanishes for the empty region and its mixed differences are
those of the complete word. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor Word)
open Block (tile region index)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L N : ℕ} {P : Sensor A c L} {κ : ℝ}

/-- The product of the letter probabilities on T. -/
@[expose] def chance (P : Sensor A c L) (x : Site → A) (T : Finset Site) (σ : Ω) : ℝ :=
  ∏ i ∈ T, (P.read σ i).mass (x i)

@[expose] def load (P : Sensor A c L) (x : Site → A) (T : Finset Site) (σ : Ω) : ℝ :=
  Real.log (total (region c L T) (chance P x T) σ)

/-- The mixed difference of the inner logarithmic integral. -/
@[expose] def mixedLoad (P : Sensor A c L) (x : Site → A) (T K J : Finset Site) (σ : Ω) : ℝ :=
  load P x T σ - load P x (T \ K) σ - load P x (T \ J) σ + load P x (T \ (K ∪ J)) σ

theorem chance_pos (P : Sensor A c L) (x : Site → A) (T : Finset Site) (σ : Ω) : 0 < chance P x T σ :=
  Finset.prod_pos fun i _ => (P.read σ i).positive (x i)

theorem chance_le (P : Sensor A c L) (x : Site → A) (T : Finset Site) (σ : Ω) : chance P x T σ ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => ((P.read σ i).positive (x i)).le) fun i _ => (P.read σ i).le_one (x i)

theorem chance_bounded (P : Sensor A c L) (x : Site → A) (T : Finset Site) :
    IsBoundedObservable (chance P x T) :=
  ⟨Finset.measurable_prod _ fun i _ => P.measurable i (x i),1,fun σ => by
    rw [abs_of_pos (chance_pos ..)]
    exact chance_le ..⟩

theorem chance_away (P : Sensor A c L) (x : Site → A) {T S : Finset Site} (h : Disjoint S T)
    (σ τ : Ω) (hs : ∀ z ∉ region c L T, σ z = τ z) : chance P x S σ = chance P x S τ := by
  refine Finset.prod_congr rfl fun i hi => P.support i (x i) fun z hz => hs z fun hB => ?_
  have he := Block.mem_tile.mp hz
  exact Finset.disjoint_left.mp h hi (he ▸ Block.mem_region.mp hB)

theorem load_congr (P : Sensor A c L) (x : Site → A) (T : Finset Site) {σ τ : Ω}
    (h : ∀ z, index c L z ∉ T → σ z = τ z) : load P x T σ = load P x T τ :=
  congrArg Real.log (total_congr (fun z hz => h z (mt Block.mem_region.mpr hz)) _)

theorem load_letters (P : Sensor A c L) {x x' : Site → A} {T : Finset Site}
    (h : ∀ i ∈ T, x i = x' i) (σ : Ω) : load P x T σ = load P x' T σ := by
  have he : chance P x T = chance P x' T := funext fun τ =>
    Finset.prod_congr rfl fun i hi => by rw [h i hi]
  rw [load,load,he]

theorem load_empty (P : Sensor A c L) (x : Site → A) (σ : Ω) : load P x ∅ σ = 0 := by
  have hr : region c L ∅ = ∅ := by
    ext z
    simp [Block.mem_region]
  have hi : incidentBonds (∅ : Finset Site) = ∅ := by
    ext e
    simp [mem_incident]
  have : IsProbabilityMeasure (reference 2 (∅ : Finset Site)) := by unfold reference; infer_instance
  rw [load,hr,total]
  simp only [chance,Finset.prod_empty,weight_fill,hi,Finset.sum_empty,mul_zero,Real.exp_zero,
    integral_const,probReal_univ,smul_eq_mul,mul_one,Real.log_one]

theorem measurable_load (P : Sensor A c L) (x : Site → A) (T : Finset Site) : Measurable (load P x T) :=
  (measurable_total (chance_bounded P x T) _).log

/-- The word outside T enters the full integral as a factor. -/
theorem free_load (P : Sensor A c L) (x : Site → A) {T : Finset Site} (hT : T ⊆ box N) (σ : Ω) :
    free P ((box N).restrict x) T σ = load P x T σ + ∑ i ∈ box N \ T, Real.log ((P.read σ i).mass (x i)) := by
  have hw : P.weight ((box N).restrict x) = fun τ => chance P x (box N \ T) τ * chance P x T τ := by
    funext τ
    rw [chance,chance,Finset.prod_sdiff hT]
    change (∏ i : ↥(box N), (P.read τ i.val).mass (x i.val)) = _
    exact Finset.prod_coe_sort (box N) fun i => (P.read τ i).mass (x i)
  have hd : Disjoint (box N \ T) T := Finset.sdiff_disjoint
  have hp : 0 < total (region c L T) (chance P x T) σ :=
    total_pos (chance_bounded ..) (chance_pos P x T) _ _
  rw [free,part,hw,total_pull (chance_away P x hd),Real.log_mul (chance_pos ..).ne' hp.ne',chance,
    Real.log_prod fun i _ => ((P.read σ i).positive (x i)).ne',add_comm]
  rfl

theorem mixed_load (P : Sensor A c L) (x : Site → A) {T K J : Finset Site} (hT : T ⊆ box N)
    (h : Disjoint K J) (σ : Ω) :
    mixedFree P ((box N).restrict x) T K J σ = mixedLoad P x T K J σ := by
  let l (i : Site) := Real.log ((P.read σ i).mass (x i))
  have hs {S : Finset Site} : ∑ i ∈ box N \ S, l i = ∑ i ∈ box N, if i ∈ S then 0 else l i := by
    rw [Finset.sum_ite,Finset.sum_const_zero,zero_add]
    exact Finset.sum_congr (by ext i; simp only [Finset.mem_sdiff,Finset.mem_filter]) fun _ _ => rfl
  have h₀ : (∑ i ∈ box N, if i ∈ T then 0 else l i) - (∑ i ∈ box N, if i ∈ T \ K then 0 else l i) -
      (∑ i ∈ box N, if i ∈ T \ J then 0 else l i) +
        (∑ i ∈ box N, if i ∈ T \ (K ∪ J) then 0 else l i) = 0 := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hd : ¬(i ∈ K ∧ i ∈ J) := fun hi => Finset.disjoint_left.mp h hi.1 hi.2
    simp only [Finset.mem_sdiff,Finset.mem_union]
    by_cases h₁ : i ∈ T <;> by_cases h₂ : i ∈ K <;> by_cases h₃ : i ∈ J <;> simp_all
  have hb {S : Finset Site} (hS : S ⊆ T) := free_load (N := N) P x (hS.trans hT) σ
  unfold mixedFree mixedLoad
  rw [hb le_rfl,hb Finset.sdiff_subset,hb Finset.sdiff_subset,hb Finset.sdiff_subset,hs,hs,hs,hs]
  linear_combination h₀

/-- Letters lower the logarithm by at most a constant per block. -/
theorem load_bounds (hκ : 0 < κ) (hP : Floor P κ) (hκ' : κ ≤ 1) (x : Site → A) (T : Finset Site) (σ : Ω) :
    T.card * Real.log κ ≤ load P x T σ - logZ (region c L T) σ ∧
      load P x T σ - logZ (region c L T) σ ≤ 0 := by
  obtain ⟨N,hN⟩ := (eventually_subset_box T).exists
  have h := free_bounds hκ hP hκ' ((box N).restrict x) T σ
  have he : free P ((box N).restrict x) T σ - logZ (region c L T) σ -
      (∑ i : ↥(box N), if i.val ∈ T then 0 else
        Real.log ((P.read σ i.val).mass ((box N).restrict x i))) =
      load P x T σ - logZ (region c L T) σ := by
    have hs : (∑ i : ↥(box N), if i.val ∈ T then 0 else
        Real.log ((P.read σ i.val).mass ((box N).restrict x i))) =
        ∑ i ∈ box N \ T, Real.log ((P.read σ i).mass (x i)) := by
      refine (Finset.sum_coe_sort (box N) fun i => if i ∈ T then 0 else
        Real.log ((P.read σ i).mass (x i))).trans ?_
      rw [Finset.sum_ite,Finset.sum_const_zero,zero_add]
      exact Finset.sum_congr (by ext i; simp only [Finset.mem_sdiff,Finset.mem_filter]) fun _ _ => rfl
    rw [free_load P x hN,hs]
    ring
  simpa only [he] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
