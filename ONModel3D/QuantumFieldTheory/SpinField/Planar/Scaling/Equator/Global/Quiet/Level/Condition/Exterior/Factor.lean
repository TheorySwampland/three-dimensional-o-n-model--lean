module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Exterior.Copy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Split the free exchange into the bonds incident to the interior
and all other bonds. If the added field vanishes there, the conditional
density of the interior coincides with that of any larger free box. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (vacuum)
open NonGaussian.Bridge.Prediction (free_density)
open LayerBridge.Exterior (read)
open LayerBridge.Surface (InRegion)
open Stress.Fixed.Construction.Displacement.Report
open Equator.Prior.Volume (Config)
open Equator.Window.Ramp
open scoped InnerProductSpace

variable {Λ I U : Finset Site} {ν : Channel.State} {o : ↥Λ} {a : ↥Λ → ℝ}

private def spin (Λ : Finset Site) (σ : Config) := StatisticalMechanics.field Λ 0 (read Λ σ)

private def outer (Λ I : Finset Site) (σ : Config) : ℝ :=
  Real.exp (betaChi * ∑ e ∈ incidentBonds Λ \ incidentBonds I,
    ⟪spin Λ σ e.1,spin Λ σ (target e)⟫_ℝ)

private theorem outer_depends : DependsOn (outer Λ I) (↑(Λ \ I) : Set Site) := by
  intro σ τ he
  have h (i : Site) (hi : i ∉ I) : spin Λ σ i = spin Λ τ i := by
    by_cases hx : i ∈ Λ
    · simp only [spin,StatisticalMechanics.field,dite_eq_left hx,LayerBridge.Exterior.read,
        he i (mem_sdiff.mpr ⟨hx,hi⟩)]
    · simp only [spin,StatisticalMechanics.field,dite_eq_right hx]
  refine congrArg (fun x => Real.exp (betaChi*x)) (sum_congr rfl fun e he' => ?_)
  obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_incident.mpr (mem_sdiff.mp he').2)
  rw [h _ h₁,h _ h₂]

private theorem split_weight (hn : neighborhood I ⊆ Λ) (σ : Config) :
    weight betaChi Λ 0 (read Λ σ) = outer Λ I σ *
      weight betaChi I (fun x => (σ x).val) (read I σ) := by
  have hv (i : Site) (hi : i ∈ neighborhood I) : spin Λ σ i = (σ i).val :=
    dite_eq_left (hn hi)
  change Real.exp (betaChi * ∑ e ∈ incidentBonds Λ,
    ⟪spin Λ σ e.1,spin Λ σ (target e)⟫_ℝ) = _
  rw [outer,weight_fill,Layer.read_own,← Real.exp_add,← mul_add,
    ← sum_sdiff (incident_mono ((subset_neighborhood I).trans hn))]
  refine congrArg (fun x => Real.exp (betaChi * (_ + x))) (sum_congr rfl fun e he => ?_)
  rw [hv _ (endpoints_mem he).1,hv _ (endpoints_mem he).2]
  rfl

private theorem free_over (hn : neighborhood I ⊆ Λ) :
    DependsOn (fun σ : Config => weight betaChi Λ 0 (read Λ σ) / Layer.density I σ)
      (↑(Λ \ I) : Set Site) := by
  intro σ τ he
  have hz (η : Pattern 2 I) : weight betaChi I (fun x => (σ x).val) η =
      weight betaChi I (fun x => (τ x).val) η := by
    have hm (x : Site) (hx : x ∈ neighborhood I) :
        fillRegion I σ η x = fillRegion I τ η x := by
      by_cases hi : x ∈ I
      · simp [fillRegion,hi]
      simp [fillRegion,hi,he x (mem_sdiff.mpr ⟨hn hx,hi⟩)]
    rw [weight_fill,weight_fill]
    refine congrArg (fun x => Real.exp (betaChi*x)) (sum_congr rfl fun e h => ?_)
    obtain ⟨ha,hb⟩ := endpoints_mem h
    unfold target at hb
    rw [hm _ ha,hm _ hb]
  have h₁ : 0 < weight betaChi I (fun x => (σ x).val) (read I σ) := Real.exp_pos _
  have h₂ : 0 < weight betaChi I (fun x => (τ x).val) (read I τ) := Real.exp_pos _
  dsimp only
  rw [split_weight hn σ,split_weight hn τ,outer_depends he,Layer.density,Layer.density,
    conditionalDensity,conditionalDensity,div_div_eq_mul_div,div_div_eq_mul_div,
    mul_right_comm,mul_right_comm (outer Λ I τ) (weight _ _ _ (read I τ)),
    mul_div_cancel_right₀ _ h₁.ne',mul_div_cancel_right₀ _ h₂.ne']
  exact congrArg _ (integral_congr_ae (ae_of_all _ hz))

theorem ghost_exterior (hν : InRegion betaChi U ν) (hi : neighborhood I ⊆ U)
    (hu : U ⊆ Λ) (ho : o.val ∉ I) (ha : 0 ≤ a) (hz : ∀ i : ↥Λ, i.val ∈ I → a i = 0)
    (σ : Config) :
    Nonempty (Exterior (graphLaw (ghost betaChi_pos.le o ha) σ) ν U I (U \ I) (Λ \ I)) := by
  have hI := (subset_neighborhood I).trans hi
  have hn : neighborhood (U \ (U \ I)) ⊆ U := by rwa [Finset.sdiff_sdiff_eq_self hI]
  let g := ghost betaChi_pos.le o ha
  let W := fun τ : Config => Real.exp (∑ i : ↥Λ, a i * ⟪(τ i.val).val,(τ o.val).val⟫_ℝ)
  have hw : DependsOn W (↑(Λ \ I) : Set Site) := by
    intro τ ξ he
    refine congrArg Real.exp (sum_congr rfl fun i _ => ?_)
    by_cases hm : i.val ∈ I
    · rw [hz i hm,zero_mul,zero_mul]
    · rw [he i.val (mem_sdiff.mpr ⟨i.property,hm⟩),he o.val (mem_sdiff.mpr ⟨o.property,ho⟩)]
  have he (τ : Config) : (profile g).f τ / Budget.actual ν U τ =
      (weight betaChi Λ 0 (read Λ τ) / Layer.density I τ) *
      (W τ / vacuum g 1 / Budget.actual ν (U \ I) τ) := by
    rw [Shell.factor hν (Subset.refl _) sdiff_subset hn,Finset.sdiff_sdiff_eq_self hI]
    change NonGaussian.Bridge.Prediction.density g 1 (read Λ τ) / _ / _ = _
    rw [ghost_density,free_density]
    have h (x y z u v : ℝ) : x*y/z/(u*v) = x/v * (y/z/u) := by
      simp only [div_eq_mul_inv,mul_inv]
      ring
    exact h _ (W τ) (vacuum g 1) _ _
  refine copy g σ (hν _ (Subset.refl _)).window hI hu ?_
  intro τ ξ ht
  have hj : read (U \ I) τ = read (U \ I) ξ :=
    funext fun i => ht _ (sdiff_subset_sdiff hu (Subset.refl _) i.property)
  have hh := free_over (hi.trans hu) ht
  dsimp only at hh ⊢
  rw [he,he,hh,hw ht,Budget.actual,Budget.actual,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change
end
