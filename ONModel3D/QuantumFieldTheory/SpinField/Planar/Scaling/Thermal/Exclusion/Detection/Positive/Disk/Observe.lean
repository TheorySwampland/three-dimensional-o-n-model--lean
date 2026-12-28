module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Bridge

/-! Convergence of continuous event insertions on the original
plane and in the Haar fibers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Bin

open Split (Mask Core Rim Base Outer rim separate trial readings radial density)
open Cross.Plane (State value agrees)

variable {S : Mask h} {J : Type} (b : Bin S J) (j : J)

variable {f : ℕ → Test (Patch h)}

theorem gate_limit (G : Observable) (hb : ∀ n, ‖(reading (f n)).val‖ ≤ 1)
    (ht : ∀ᵐ σ ∂vacuum, Tendsto (fun n => f n (coord h σ))
      atTop (𝓝 (b.mark j (coord h σ)))) :
    Tendsto (fun n => trial h ((reading (f n)).val * G))
      atTop (𝓝 (b.gate j (trial h G))) := by
  let x := trial h G
  let y := b.gate j x
  let H := b.mark j ∘ coord h
  have hz : (∫ σ, (value y σ - H σ * value x σ)^2 ∂vacuum) = 0 := by
    refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero ..)
    filter_upwards [b.gate_ae j x] with σ he
    change (value (b.gate j x) σ - _ * _)^2 = _
    rw [he]
    by_cases hm : coord h σ ∈ b.cell j <;> simp [event,H,mark,hm]
  have hk := Split.angle_error y x (fun n => reading (f n)) (H := H) hb ht
  rw [hz] at hk
  rw [tendsto_iff_dist_tendsto_zero]
  have hd := hk.sqrt
  rw [Real.sqrt_zero] at hd
  refine hd.congr (fun n => ?_)
  let F := reading (f n)
  let z := trial h (F.val * G)
  change Real.sqrt (∫ σ, (value y σ - F.val σ * value x σ)^2 ∂vacuum) = dist z y
  rw [dist_comm,dist_eq_norm,← Cross.Plane.embed.norm_map,map_sub]
  refine Eq.trans ?_ (Real.sqrt_sq (norm_nonneg _))
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine congrArg Real.sqrt (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub (Cross.Plane.embed y) (Cross.Plane.embed z),agrees y,agrees z,
    Split.trial_mul (h := h) F.property G] with σ hd hy hz hm
  change value z σ = (⇑F.val * value x) σ at hm
  rw [Real.inner_apply,hd,Pi.sub_apply,hy,hz,hm,Pi.mul_apply,sq]

theorem branch_limit
    (ht : ∀ᵐ x ∂prior (Patch h), Tendsto (fun n => f n x) atTop (𝓝 (b.mark j x))) :
    ∀ᵐ p ∂Split.law S, ∀ᵐ x ∂prior (Core S),
      Tendsto (fun n => f n ((separate S).symm (p.2,x))) atTop
        (𝓝 (b.mark j ((separate S).symm (p.2,x)))) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Patch h => Spin 2) S
  have hm : MeasurePreserving e.symm
      ((prior (Rim S)).prod (prior (Core S))) (prior (Patch h)) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ => sphereLaw 2) S).symm
  have hn : MeasurePreserving Prod.snd (Split.law S) (prior (Rim S)) := measurePreserving_snd
  exact hn.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod (hm.quasiMeasurePreserving.ae ht))

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
