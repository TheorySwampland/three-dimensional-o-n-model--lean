module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Focus.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relocate.Limit
import Mathlib.Tactic.Linarith

/-! The spatial translate followed by the disk inversion preserves
the second norm of the reading and transports each signed source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Relocate

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius Scales)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project future past halfSpace recordSpace)
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field.Annulus (moveEquiv)
open Disk (shiftKeeps)
open Inversion (denominator denominator_pos)
open scoped Topology ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ d A B : ℝ} {w : ℂ} {F : Point 2 → ℝ}
    {hu : Stress.UnitCovariance (Q.map fun v => c • v) Δ}
    {X Y : Lp ℝ 2 Q.toMeasure}

open Disk (Related lawCircle toDisk)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_inner)

variable {R : ℝ} {hd : Scales Q Δ} {hc : Stress.ConformalLaw Q Δ}
    {hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q} {hR : 0 < R}

def Across (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q) (w : ℂ) (hR : 0 < R)
    (X Y : Lp ℝ 2 Q.toMeasure) : Prop :=
  Related hd hc hm (Disk.pole R) (Disk.circle_pos hR) (relocate hc w X) Y

theorem across (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hw : ‖w‖ ≤ B)
    (h : Upper (3-Δ) A F) (hA : 0 ≤ A) (hX : DensityReads hu (future.indicator F) X)
    (hY : DensityReads hu (future.indicator (Focus.source R (3-Δ) (moved w F))) Y) :
    Across hd hc hm w hR X Y := by
  have hp : 0 ≤ 3-Δ := by linarith only [hΔ.2]
  have k := upper hw hp h hA
  have l := Focus.upper hR hp k (by unfold coefficient; positivity)
  exact Disk.transfer hd hc hm hu ⟨hΔ.1,by linarith only [hΔ.2]⟩ _ (Disk.circle_pos hR)
    k l (Inversion.density_eq _ _ _ _) (reads hc w hΔ h hA hX) hY

theorem related_norm (h : Related hd hc hm w hR X Y) : ‖X‖ = ‖Y‖ := by
  unfold Related at h
  have he := Disk.Change.Pairs.inner h h
  rw [LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,complexVector_inner,
    complexVector_inner,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective he)

theorem Across.norm (h : Across hd hc hm w hR X Y) : ‖X‖ = ‖Y‖ :=
  ((relocate hc w).norm_map X).symm.trans (related_norm h)

theorem Across.source (h : Across hd hc hm w hR X Y) (f : ℝ → ℝ) (hf : Measurable f)
    (hx : MemLp (fun z => exp (f (X z))) 2 Q.toMeasure)
    (hy : MemLp (fun z => exp (f (Y z))) 2 Q.toMeasure) :
    toDisk hd hc hm hR ((shiftKeeps hc w).symm.act (fieldSource hx)) = fieldSource hy := by
  let k := (shiftKeeps hc w).symm
  have he : ⇑(k.lift (Level.lift hx)) =ᵐ[Q.toMeasure]
      (fun t => (exp (f t):ℂ)) ∘ (relocate hc w X) := by
    filter_upwards [k.lift_ae (Level.lift hx),k.preserving.quasiMeasurePreserving.ae_eq_comp (lift_ae hx),
      relocate_ae hc w X] with y h₁ h₂ h₃
    rw [h₁,h₂]
    exact congrArg (fun z : ℝ => (exp (f z):ℂ)) h₃.symm
  have hh : toDisk hd hc hm hR (k.act (expVector hx)) = expVector hy := by
    rw [expVector,k.act_project]
    unfold Across at h
    exact h.project (f := fun t => (exp (f t):ℂ))
      (Complex.continuous_ofReal.measurable.comp (measurable_exp.comp hf)) he (lift_ae hy)
  change toDisk hd hc hm hR (k.act (fieldSource hx)) = _
  rw [fieldSource,fieldSource,map_smul,map_smul,hh,← hh,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Relocate
