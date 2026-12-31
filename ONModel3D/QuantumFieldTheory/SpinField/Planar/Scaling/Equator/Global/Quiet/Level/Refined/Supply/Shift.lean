module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relocate.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relocate.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Decay.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer both signed waves through a common motion and lift
the field sign symmetry to the physical algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Supply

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

open Metric NonGaussian
open UniqueCFT.Modular (Cyclic standard)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Level.Even.Sign (antipode)
open Level.Even (Positive)
open Relocate (moved Across)
open Quarter (Control)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {R C ε : ℝ}
    {hd : Scales Q Δ} {hc : Stress.ConformalLaw Q Δ}
    {hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

def Slides (hc : Stress.ConformalLaw Q Δ) (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) : Prop :=
  ∀ (w : ℂ) (R : ℝ), ∃ u : Motion H, u G.vacuum = G.vacuum ∧
    conjugate u (planeNet G.net (ball 0 R)) = planeNet G.net (ball w R) ∧
    ∀ z, u (j z) = j ((shiftKeeps hc w).act z)

def Reverses (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) (k : Keeps Q antipode) : Prop :=
  ∃ u : Motion H, u G.vacuum = G.vacuum ∧ (∀ z, u (j z) = j (k.act z)) ∧
    ∀ E, conjugate u (planeNet G.net E) = planeNet G.net E

theorem flip {k : Keeps Q antipode} (h : Reverses G j k) (a : Positive hu X)
    (hx : MemLp (fun z => exp (X z)) 2 Q.toMeasure)
    (hy : MemLp (fun z => exp (-X z)) 2 Q.toMeasure) :
    Decay.Flip (planeNet G.net) G.vacuum (j (fieldSource hx)) (j (fieldSource hy)) := by
  obtain ⟨u,hΩ,hj,hm⟩ := h
  have he : k.lift (Level.lift hx) = Level.lift hy := by
    refine Lp.ext ?_
    filter_upwards [k.lift_ae (Level.lift hx),k.preserving.quasiMeasurePreserving.ae_eq_comp (lift_ae hx),
      lift_ae hy,Quarter.negative a k] with w h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃]
    exact congrArg (fun z : ℝ => (exp z:ℂ)) h₄
  have hh : k.act (expVector hx) = expVector hy := by rw [expVector,k.act_project,he,expVector]
  refine ⟨u,hΩ,?_,hm⟩
  rw [hj,fieldSource,fieldSource,map_smul,hh,Quarter.norm_equal a k hx hy]

theorem transfer (hs : Slides hc G j) (ha : Disk.Covers hd hc hm G j)
    {hR : 0 < R} (h : Across hd hc hm w hR X Y)
    (hx : MemLp (fun z => exp (X z)) 2 Q.toMeasure)
    (hy : MemLp (fun z => exp (-X z)) 2 Q.toMeasure)
    (hu : MemLp (fun z => exp (Y z)) 2 Q.toMeasure)
    (hv : MemLp (fun z => exp (-Y z)) 2 Q.toMeasure)
    (a : Control (G.net.cut 0) G.vacuum (j (fieldSource hu)) (j (fieldSource hv)) C ε) :
    Control (planeNet G.net (ball w R)) G.vacuum (j (fieldSource hx)) (j (fieldSource hy)) C ε := by
  obtain ⟨u,hΩ,hM,hj⟩ := hs w R
  obtain ⟨v,h₀,hN,hi⟩ := ha.inverse hR
  have he (z : space Q) : u.symm (j z) = j ((shiftKeeps hc w).symm.act z) := by
    apply u.symm_apply_eq.mpr
    rw [hj,Keeps.act_symm]
  have hf := Relocate.control v h₀ hN
    ((hi _).trans (congrArg j (h.source id measurable_id hx hu)))
    ((hi _).trans (congrArg j (h.source Neg.neg measurable_id.neg hy hv))) a
  have hh : conjugate u⁻¹ (planeNet G.net (ball w R)) = planeNet G.net (ball 0 R) := by
    rw [← hM,UniqueCFT.Geometry.Wedge.conjugate_inv]
  exact Relocate.control u⁻¹ (u.symm_apply_eq.mpr hΩ.symm) hh (he _) (he _) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Supply
