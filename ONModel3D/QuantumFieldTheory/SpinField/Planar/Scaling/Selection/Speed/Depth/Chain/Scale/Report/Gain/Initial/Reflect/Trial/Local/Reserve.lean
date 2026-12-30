module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Local.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Local.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single reserve pays for the change in the conditional law of the
current cell when all earlier spins and letters outside its key change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open ProbabilityTheory
open Stress.Fixed.Construction (Animal.Rooted)
open Stress.Fixed.Construction.Mesh.Root.Probe
open Recovery.Layer.Band (domain rim depth guard rate rate_pos prefactor prefactor_pos long)
open scoped ProbabilityTheory
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- Every translated comparison domain strictly inside the report
inherits its local estimate. -/
theorem small_window {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L R t : ℕ} {P : Sensor A 0 L} {p : Reference.Letters A} {κ δ δ₀ : ℝ} {i : Site}
    (h : Reported ν p P κ δ) (hδ : δ ≤ δ₀) (ht : 16 ≤ t) (hR : move i (box t) ⊆ box R) :
    P.Small R (move i (domain t)) δ₀ := by
  have ends (d : ℤ) (hd : |d| ≤ (t:ℤ)) (j : Fin 3) :
      -(R:ℤ) ≤ i j + d ∧ i j + d ≤ (R:ℤ) := by
    have hx : (fun a => i a+d) ∈ move i (box t) :=
      in_window.mpr fun a => by simpa using hd
    exact (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp (hR hx) j
  have hp (j) := ends t (by simp) j
  have hn (j) := ends (-(t:ℤ)) (by simp) j
  have hR' : 4 ≤ R := by have := hp 0; have := hn 0; omega
  intro v hv
  refine (h.small R hR' v ?_).trans hδ
  change v ∈ box (R-4)
  refine (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun j => ?_
  have := hp j
  have := hn j
  have hh := abs_le.mp ((in_window (t := t-4)).mp hv j)
  omega

theorem key_compare (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ C c : ℝ, 0 < δ₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L R t : ℕ} {P : Sensor A 0 L} {p : Reference.Letters A} {κ δ : ℝ} {i : Site} {T : Finset Site},
      Reported ν p P κ δ → δ ≤ δ₀ → 16 ≤ t → move i (box t) ⊆ box R → i ∈ T → T ⊆ box R →
      ∃ Z : Word A R × Ω → ℝ, (∃ B, Test Z B) ∧ (∀ q, 0 ≤ Z q) ∧
        (∫ q, Z q ∂samples ν p P R) ≤ C*(1+(t:ℝ))^2*Real.exp (-(c*t)) ∧
        ∀ q q' : Word A R × Ω, key L t T i q = key L t T i q' →
          ∀ f : Ω → ℝ, Test f 1 → DependsOn f (tile 0 L i : Set Site) →
          |(∫ ξ, f ξ ∂(resample P q.1 T q.2).toMeasure) -
            ∫ ξ, f ξ ∂(resample P q'.1 T q'.2).toMeasure| ≤ Z q + Z q' := by
  obtain ⟨ε,C,hε,hC,hc⟩ := Probe.uniform
  obtain ⟨δ₀,hδ₀,hp⟩ := Sensor.product hν Current.bounded_twist hε
  refine ⟨δ₀,prefactor C,rate,hδ₀,prefactor_pos hC,rate_pos,?_⟩
  intro A _ _ _ _ L R t P p κ δ i T h hδ ht hR hi hT
  let U := move i (domain t)
  let O := move i (rim t)
  let k := depth 0 t
  let μ := samples ν p P R
  let r (j : Site) (q : Word A R × Ω) : ℝ := if j ∈ U then P.localError j q.1 q.2 else 0
  have hrm (j : Site) : Measurable (r j) := measurable_from_prod_countable_right fun y => by
    by_cases hj : j ∈ U
    · simpa only [r,ite_eq_left hj] using (P.localError_test j y).1
    simp only [r,ite_eq_right hj]
    exact measurable_const
  have hsamp : Samples μ r ε := by
    refine ⟨hrm,fun j q => ?_,fun S hS => ?_⟩
    · unfold r
      split
      · exact P.localError_mem ..
      · exact ⟨le_rfl,zero_le_one⟩
    · by_cases hsub : S ⊆ U
      · have hs := small_window h hδ ht hR
        refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun q => ?_)))
          (hp (h.records R) hs S hsub hS)
        exact Finset.prod_congr rfl fun j hj =>
          (ite_eq_left (hsub hj)).trans (congrFun (P.world_score (hsub hj) q.1) q.2).symm
      · obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hsub
        have he (q : Word A R × Ω) : ∏ v ∈ S, r v q = 0 :=
          prod_eq_zero hj (ite_eq_right hj')
        simp only [he,integral_zero]
        exact pow_nonneg hε.le _
  obtain ⟨W,⟨B,hB⟩,hW,hmean,hpay⟩ := hc hsamp O k
  have hWy (y : Word A R) : Test (fun σ => W (y,σ)) B := hB.comp measurable_prodMk_left
  let M (q : Word A R × Ω) := ∫ ξ, W (q.1,ξ) ∂(resample P q.1 T q.2).toMeasure
  have hM : Test M B :=
    ⟨measurable_from_prod_countable_right fun y => (resample_test (hWy y)).1,
      fun q => (resample_test (hWy q.1)).2 q.2⟩
  have hstay : (∫ q, M q ∂μ) = ∫ q, W q ∂μ := by
    rw [Measure.integral_compProd (hM.integrable _),Measure.integral_compProd (hB.integrable _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact Stress.Fixed.Construction.Posterior.conditioned.gibbs _ (P.measurable_code y) 0
      (free_isGibbs hν) _ (hWy y)
  let e := Real.exp (-(decay*k))
  let a := O.card * Real.exp charge
  have he : 0 ≤ e := (Real.exp_pos _).le
  have ha : 0 ≤ a := by positivity
  have hM₀ (q) : 0 ≤ M q := integral_nonneg fun ξ => hW _
  refine ⟨fun q => e * (a+2*M q),⟨e * (a+2*B),?_⟩,?_,?_,?_⟩
  · refine ⟨(measurable_const.add (hM.1.const_mul 2)).const_mul _,fun q => ?_⟩
    rw [abs_of_nonneg (by have := hM₀ q; positivity)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM.2 q)) zero_le_two)) he
  · intro q
    have := hM₀ q
    positivity
  · have hcard : O.card = (rim t).card := card_map _
    have hq : (∫ q, e * (a + 2 * M q) ∂μ) = e * (a + 2 * ∫ q, W q ∂μ) := by
      have h₁ : (∫ q, 2 * M q ∂μ) = 2 * ∫ q, W q ∂μ := by rw [integral_const_mul,hstay]
      have h₂ : (∫ _, a ∂μ) = a := by rw [integral_const,probReal_univ,one_smul]
      rw [integral_const_mul,integral_add (integrable_const a) ((hM.integrable μ).const_mul 2),h₁,h₂]
    have hh := long hC (show 0+16 ≤ t from ht)
    rw [← hcard,Nat.cast_zero,sub_zero] at hh
    exact hq.trans_le ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hmean zero_le_two)) he).trans hh)
  · intro q q' heq f hf hl
    obtain ⟨hy,hσ⟩ := key_same heq
    have hg : Guard U O {i} k := by
      have hb := guard_move (guard (show 0+16 ≤ t from ht)) i
      have hm : i ∈ move i (box 0) := in_window.mpr fun j => by simp
      exact ⟨hb.disjoint,hb.shell,singleton_subset_iff.mpr (hb.inside hm),
        fun v hv => hb.distant v ((mem_singleton.mp hv).symm ▸ hm)⟩
    refine (full_pair ht hg hi hT hB hW hpay hy hσ hf hl).trans_eq ?_
    unfold M e a
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
