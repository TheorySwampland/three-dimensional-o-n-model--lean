module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Change

/-! The positive law of records on any finite region. Sitewise projections
are integrated before the hidden spins are averaged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open Meet.Prefix (collect)
open Meet.Taylor (logChange)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X W F C B : Type} [Fintype X] [Fintype W] [Fintype F] [Fintype C] [Fintype B]
    {L L' : ℕ} {P : Sensor F 0 L} {Q : Sensor F 0 L'} {D : Sensor X 0 L} {D' : Sensor X 0 L'}
    {a : X → F} {c : X → C} {b : X → B} {K : F → Law C} {T : C → B → ℝ}
    {ν : ProbabilityMeasure Ω} {V : Finset Site}

def prob (D : Sensor X 0 L) (x : ↥V → X) (σ : Ω) := ∏ i, (D.read σ i.val).mass (x i)

theorem prob_pos (D : Sensor X 0 L) (x : ↥V → X) (σ : Ω) : 0 < prob D x σ :=
  (Law.array fun i : ↥V => D.read σ i.val).positive x

theorem prob_integrable (ν : ProbabilityMeasure Ω) (D : Sensor X 0 L) (x : ↥V → X) :
    Integrable (prob D x) ν.toMeasure := by
  have hm : Measurable (prob D x) := measurable_prod _ fun i _ => D.measurable i.val (x i)
  refine (integrable_const (μ := ν.toMeasure) (1:ℝ)).mono' hm.aestronglyMeasurable
    (.of_forall fun σ => ?_)
  rw [Real.norm_of_nonneg (prob_pos ..).le]
  exact (Law.array fun i : ↥V => D.read σ i.val).le_one x

def field (ν : ProbabilityMeasure Ω) (D : Sensor X 0 L) (V : Finset Site) : Law (↥V → X) where
  mass x := ∫ σ, prob D x σ ∂ν.toMeasure
  positive x := by
    refine (integral_pos_iff_support_of_nonneg (fun _ => (prob_pos ..).le)
      (prob_integrable ν D x)).mpr ?_
    have hs : Function.support (prob D x) = Set.univ :=
      Set.eq_univ_of_forall fun _ => (prob_pos ..).ne'
    rw [hs,measure_univ]
    exact one_pos
  total := by
    rw [← integral_finsetSum _ fun x _ => prob_integrable ν D x]
    have ht (σ : Ω) : ∑ x : ↥V → X, prob D x σ = 1 :=
      (Law.array fun i : ↥V => D.read σ i.val).total
    simp only [ht,integral_const,probReal_univ,one_smul]

theorem field_box (ν : ProbabilityMeasure Ω) (D : Sensor X 0 L) {n : ℕ} (x : Word X n) :
    (field ν D (box n)).mass x = D.mass ν x := rfl

theorem field_entries [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : ProbabilityMeasure Ω) (D : Sensor X 0 L) (x : ↥V → X) :
    (field ν D V).mass x = entries ((reader D).draw ν) V x :=
  ((reader D).draw_entries ν V x).symm

omit [Fintype W] in
theorem field_project (ν : ProbabilityMeasure Ω) (D : Sensor X 0 L) (V : Finset Site)
    (u : ↥V → X → W) (w : ↥V → W) :
    collect (fun x i => u i (x i)) (field ν D V).mass w =
      ∫ σ, ∏ i, collect (u i) (D.read σ i.val).mass (w i) ∂ν.toMeasure := by
  unfold collect
  simp only [field]
  rw [← integral_finsetSum _ fun x _ => prob_integrable ν D x]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [prod_univ_sum]
  refine sum_congr (ext fun x => ?_) fun _ _ => rfl
  simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
  exact ⟨fun h i => congrFun h i,fun h => funext h⟩

theorem Reads.atom (h : Reads D P a) (σ i f) :
    collect a (D.read σ i).mass f = (P.read σ i).mass f := by
  simpa [Meet.Prefix.collect,Law.mean,sum_filter] using h σ i fun z => if z = f then 1 else 0

theorem Reads.project (h : Reads D P a) (ν : ProbabilityMeasure Ω) (V : Finset Site) (w : ↥V → F) :
    collect (fun x => a ∘ x) (field ν D V).mass w = (field ν P V).mass w := by
  refine (field_project ν D V (fun _ => a) w).trans ?_
  simp only [h.atom]
  rfl

theorem field_pair (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (K : F → Law C)
    (x : ↥V → F × C) :
    (field ν (duo P K) V).mass x =
      (field ν P V).mass (Prod.fst ∘ x) * ∏ i, (K (x i).1).mass (x i).2 := by
  simp only [field,prob,duo,Function.comp_apply,prod_mul_distrib,integral_mul_const]

theorem pair_log (ν : ProbabilityMeasure Ω) (P : Sensor F 0 L) (Q : Sensor F 0 L') (K : F → Law C)
    (x : ↥V → F × C) :
    logChange (field ν (duo P K) V) (field ν (duo Q K) V) x =
      logChange (field ν P V) (field ν Q V) (Prod.fst ∘ x) := by
  have h : 0 < ∏ i, (K (x i).1).mass (x i).2 := prod_pos fun i _ => (K _).positive _
  rw [logChange,field_pair,field_pair,mul_div_mul_right _ _ h.ne']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
