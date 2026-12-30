module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Poly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The posterior of a block sum of a local letter function has a hidden
function and a private change at the origin, as soon as the function is
short compared with the free margin of the blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory ProbabilityTheory Reference
open Critical Stress.Fixed Meet
open Meet.Reading (Hilbert event measurable_event)
open Recovery.Layer.Band (window)
open Recovery.Layer.Band.Tree (one combine child transition)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical RealInnerProductSpace ProbabilityTheory

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℓ M ρ r : ℕ}

/-- The block sum of a letter function. -/
def summedBlock (M : ℕ) (F : (Site → A) → ℝ) (w : Site → A) : ℝ :=
  ∑ d ∈ box M, F (Reference.shift d w)

/-- The hidden function of the block sum. -/
def startValue (U : Sensor Ω A) (M : ℕ) (F : (Site → A) → ℝ) (σ : Ω) : ℝ :=
  ∑ d ∈ box M, ∫ w, F (Reference.shift d w) ∂U.given σ

/-- The private change of the new letter at the origin. -/
def startChange (U : Sensor Ω A) (T : Site → Word A M → Law A) (F : (Site → A) → ℝ) (σ : Ω)
    (a : A) : ℝ := ∑ d ∈ box M, covariance U σ T F d a

theorem covariance_zero (U : Sensor Ω A) (σ : Ω) {T : Site → Word A M → Law A} (hT : Central M ρ T)
    {F : (Site → A) → ℝ} (hF : DependsOn F (box r : Set Site)) (d : Site) :
    ∑ a, covariance U σ T F d a = 0 := by
  have h₁ := patch_depends hF d
  have hz (a : A) := zone_depends hT 0 a
  have hi (a : A) : Integrable (fun w => F (Reference.shift d w)*(T 0 (block M 0 w)).mass a) (U.given σ) :=
    word_integrable (V := patch r d ∪ zone M ρ 0) (fun w w' h => congrArg₂ (·*·)
      (h₁ fun i hi => h i (Finset.mem_coe.mpr (mem_union_left _ (Finset.mem_coe.mp hi))))
      (hz a fun i hi => h i (Finset.mem_coe.mpr (mem_union_right _ (Finset.mem_coe.mp hi))))) _
  simp only [covariance]
  rw [sum_sub_distrib,← mul_sum,← integral_finsetSum _ fun a _ => hi a,
    ← integral_finsetSum _ fun a _ => word_integrable (hz a) _]
  simp only [← mul_sum,Law.total,mul_one]
  rw [integral_const,probReal_univ,one_smul,mul_one,sub_self]

theorem covariance_far (U : Sensor Ω A) (σ : Ω) {T : Site → Word A M → Law A} (hT : Central M ρ T)
    {F : (Site → A) → ℝ} (hF : DependsOn F (box r : Set Site)) {d : Site}
    (hd : Disjoint (patch r d) (zone M ρ 0)) (a : A) : covariance U σ T F d a = 0 := by
  rw [covariance,zone_mul U σ hd (patch_depends hF d) (zone_depends hT 0 a),sub_self]

/-- All new letters in a box, for fixed spins. -/
theorem start_score (P : Recovery.Letter.Sensor A 0 ℓ) (P' : Recovery.Letter.Sensor A 0 (combine M ℓ))
    (σ : Ω) (hr : r ≤ ρ) (hρ : ρ ≤ M) {T : Site → Word A M → Law A} (hT : Central M ρ T)
    (hP : ∀ i a, (P'.read σ i).mass a = ((one P M T).output.read σ i).mass a)
    {F : (Site → A) → ℝ} (hF : DependsOn F (box r : Set Site)) {S : Finset Site} (h₀ : 0 ∈ S)
    (x : ↥S → A) (v : Site → A) (hv : S.restrict v = x) :
    ∫ w, summedBlock M F w*∏ i ∈ S, (T i (block M i w)).mass (v i) ∂(reader P).given σ =
      score (reader P') (startValue (reader P) M F) (startChange (reader P) T F) S x σ := by
  let u (i : Site) := ((reader P').read σ i).mass (v i)
  have hu (i : Site) : ∫ w, (T i (block M i w)).mass (v i) ∂(reader P).given σ = u i :=
    (block_mean P T σ i (v i)).symm.trans (hP i (v i)).symm
  have hi (d : Site) : Integrable (fun w => F (Reference.shift d w)*
      ∏ i ∈ S, (T i (block M i w)).mass (v i)) ((reader P).given σ) := by
    refine word_integrable (V := patch r d ∪ S.biUnion (zone M ρ)) (fun w w' h => ?_) _
    refine congrArg₂ (·*·) (patch_depends hF d fun i hi =>
      h i (Finset.mem_coe.mpr (mem_union_left _ (Finset.mem_coe.mp hi)))) (prod_congr rfl fun i hi => ?_)
    exact zone_depends hT i (v i) fun j hj => h j (Finset.mem_coe.mpr (mem_union_right _
      (mem_biUnion.mpr ⟨i,hi,Finset.mem_coe.mp hj⟩)))
  have h₁ : ∫ w, summedBlock M F w*∏ i ∈ S, (T i (block M i w)).mass (v i) ∂(reader P).given σ =
      (startValue (reader P) M F σ*u 0+startChange (reader P) T F σ (v 0))*∏ i ∈ S.erase 0, u i := by
    simp only [summedBlock,sum_mul]
    rw [integral_finsetSum _ fun d _ => hi d]
    unfold startValue startChange
    rw [sum_mul,← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [block_split (reader P) σ hr hρ hT hF hd h₀ v]
    simp only [hu]
  have hx (i : ↥S) : v i.val = x i := congrFun hv i
  have h₂ : prob (reader P') S x σ = u 0*∏ i ∈ S.erase 0, u i := by
    rw [mul_prod_erase S u h₀,← prod_coe_sort S u]
    exact prod_congr rfl fun i _ => by rw [← hx i]
  have h₃ : 0 < u 0 := ((reader P').read σ 0).positive _
  rw [h₁,score,mark,dite_eq_left h₀,h₂,← hx ⟨0,h₀⟩]
  change _ = (_+startChange (reader P) T F σ (v 0)/u 0)*_
  field_simp

variable {ν : ProbabilityMeasure Ω} {p p' : Letters A} {P : Recovery.Letter.Sensor A 0 ℓ}
    {P' : Recovery.Letter.Sensor A 0 (combine M ℓ)} {κ κ' δ δ' : ℝ}

/-- The integral of a letter function over one word. -/
theorem word_average (h : Reported ν p P κ δ) {V : Finset Site} {g : (Site → A) → ℝ}
    (hg : DependsOn g (V : Set Site)) (S : Finset Site) (x : ↥S → A) :
    ∫ y in event S x, g y ∂p.toMeasure =
      ∫ σ, ∫ w, (event S x).indicator (fun _ => (1:ℝ)) w*g w ∂(reader P).given σ ∂ν.toMeasure := by
  have hI := event_depends (A := A) S x
  have hf : DependsOn (fun w => (event S x).indicator (fun _ => (1:ℝ)) w*g w)
      ((S ∪ V : Finset Site) : Set Site) := fun w w' e => congrArg₂ (·*·)
    (hI fun i hi => e i (Finset.mem_coe.mpr (mem_union_left _ (Finset.mem_coe.mp hi))))
    (hg fun i hi => e i (Finset.mem_coe.mpr (mem_union_right _ (Finset.mem_coe.mp hi))))
  have hv := visible h.draw
  have h₁ : ∫ y in event S x, g y ∂p.toMeasure =
      ∫ y, (event S x).indicator (fun _ => (1:ℝ)) y*g y ∂p.toMeasure := by
    rw [← integral_indicator (measurable_event S x)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ event S x
    · simp only [Set.indicator_of_mem hy,one_mul]
    · simp only [Set.indicator_of_notMem hy,zero_mul]
  rw [h₁,← hv.map_eq,integral_map hv.measurable.aemeasurable
    (word_measurable hf).aestronglyMeasurable,joint]
  refine Measure.integral_compProd ?_
  obtain ⟨B,hB⟩ := word_bounded hf
  exact (integrable_const B).mono' ((word_measurable hf).comp measurable_snd).aestronglyMeasurable
    (.of_forall fun q => hB q.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
