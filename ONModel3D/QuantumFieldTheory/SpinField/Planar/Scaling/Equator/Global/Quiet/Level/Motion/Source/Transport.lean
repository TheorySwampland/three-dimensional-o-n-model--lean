module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Related
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Test

/-! A circle transports an upper density to its conformal transform.
The action passes from compact tests to the readings in square mean,
then to every square integrable function of a reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project future past halfSpace recordSpace)
open Planar.Recovery.Plane.Footprint (planeLift)
open scoped Topology
open UniqueCFT.Entropy.Kosaki (complexVector)
open Projection (Inside)
open Stress.Multiple.Expansion.Window (kelvin)

variable {Q : FieldLaw 2} {Δ s c : ℝ}
    (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    (hu : Stress.UnitCovariance (Q.map fun ω => c • ω) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (w : ℂ) (hs : 0 < s)

theorem recenter_value (Δ c : ℝ) (f : RealTest) (ω : Field 2) :
    Level.value c f (recenter Δ w hs ω) = Level.value c (centreTest Δ w hs f) ω := by
  change c * ω (scaleTest Δ (inv_pos.mpr hs)
    (SchwartzMap.compSubConstCLM ℝ (-planeLift w) (componentTest 0 f))) =
      c * ω (componentTest 0 (centreTest Δ w hs f))
  rw [move_component,scale_component,centreTest]
  simp only [inv_inv]

theorem pullCircle_reading (f : RealTest) :
    ⇑(pullCircle hd hc w hs (complexVector (reading hu f))) =ᵐ[Q.toMeasure] fun ω =>
      (Level.value c (centreTest Δ w hs f) ω : ℂ) := by
  have he : ⇑(complexVector (reading hu f)) =ᵐ[Q.toMeasure] fun ω =>
      (Level.value c f ω : ℂ) :=
    (Complex.ofRealCLM.coeFn_compLp' _).trans ((reading_ae hu f).fun_comp Complex.ofReal)
  exact (pullCircle_ae hd hc w hs he).trans (.of_forall fun ω => congrArg Complex.ofReal
    (recenter_value w hs Δ c f ω))

theorem related_reading {f : RealTest} (hf : Inside future f) :
    Related hd hc hm w hs (reading hu f) (reading hu (circleTest Δ w hs f)) := by
  have hk := kelvin_pairs hc hm (fun _ : Fin 1 => 0) (fun _ => centreTest Δ w hs f)
    (fun _ => centreTest_good Δ w hs hf) (fun t => ((c * t 0 : ℝ) : ℂ)) (by fun_prop)
  have h' := pullCircle_reading hd hc hu w hs (circleTest Δ w hs f)
  rw [centreTest_circle] at h'
  exact hk.congr (pullCircle_reading hd hc hu w hs f).symm h'.symm

variable {A B : ℝ} {F G : Point 2 → ℝ} {X Y : Lp ℝ 2 Q.toMeasure}

private theorem cut_inside (hF : Upper (3-Δ) A F) (n : ℕ) : Inside future (hF.cut n) :=
  ⟨Upper.cut_compact _ _,hF.cut_support n⟩

theorem turn_exhaust (hF : Upper (3-Δ) A F) (hG : Upper (3-Δ) B G)
    (he : ∀ x ∈ future, G x = factor w s x ^ (3-Δ) * F (turn w s x)) :
    Exhausts Δ B (fun n => circleTest Δ w hs (hF.cut n)) (future.indicator G) := by
  have hv (n x) : circleTest Δ w hs (hF.cut n) x =
      future.indicator G x * curb n (turn w s x) := by
    by_cases hx : x ∈ future
    · rw [indicator_of_mem hx,circleTest_apply Δ w hs (cut_inside hF n),Upper.cut_apply,
        he x hx,mul_assoc]
    · rw [indicator_of_notMem hx,zero_mul]
      exact image_eq_zero_of_notMem_tsupport fun h => hx
        ((circleTest_inside Δ w hs (cut_inside hF n)).2 h)
  have hz (x) : 0 ≤ future.indicator G x := indicator_nonneg (fun y _ => hG.nonneg y) x
  refine ⟨fun n => ⟨(circleTest_inside Δ w hs (cut_inside hF n)).1,fun x => ?_⟩,
    fun n x => ?_,fun x => ?_⟩
  · rw [hv]
    exact mul_nonneg (hz _) (curb_nonneg _ _)
  · rw [hv]
    refine (mul_le_of_le_one_right (hz x) (curb_le _ _)).trans ?_
    exact (indicator_le_self' (fun _ _ => hG.nonneg _) x).trans (hG.le x)
  · refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ future
    · filter_upwards [curb_eventually (turn_future w hs hx)] with n hn
      rw [hv,hn,mul_one]
    · exact .of_forall fun n => by
        dsimp only
        rw [hv,indicator_of_notMem hx,zero_mul]

include hΔ in
theorem transfer (hF : Upper (3-Δ) A F) (hG : Upper (3-Δ) B G)
    (he : ∀ x ∈ future, G x = factor w s x ^ (3-Δ) * F (turn w s x))
    (hX : DensityReads hu (future.indicator F) X) (hY : DensityReads hu (future.indicator G) Y) :
    Related hd hc hm w hs X Y :=
  Related.limit (fun n => related_reading hd hc hm hu w hs (cut_inside hF n))
    (hX.limit hΔ hF.exhaust) (hY.limit hΔ (turn_exhaust w hs hF hG he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
