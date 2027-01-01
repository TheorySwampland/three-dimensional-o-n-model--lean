module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Generate
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith

/-! Continue a compact scalar generator up to and past each admissible angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc


open Critical Critical.Interaction Filter MeasureTheory Set Real
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Scalar (Test Placement)
open scoped Topology InnerProductSpace Matrix

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ A s R θ : ℝ}
    {G : Ground H} {U : Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    {d : Scalar.Law Q c Δ} {b : Test Q c} {w : ℂ}

open scoped Classical

def point (b : Test Q c) (d : Scalar.Law Q c Δ) (w : ℂ) (θ : ℝ) : Test Q c :=
  if h : b.Good θ then (b.turn d.tilts h).offset d.conformal (-w) else b

theorem point_eq (h : b.Good θ) :
    point b d w θ = (b.turn d.tilts h).offset d.conformal (-w) := by
  rw [point,dite_eq_left h]

theorem near (h : b.Good θ) : ∀ᶠ t in 𝓝 θ, b.Good t := by
  have ht : Tendsto (fun t => t-θ) (𝓝 θ) (𝓝 0) := by simpa using (tendsto_id (x := 𝓝 θ)).sub_const θ
  exact (ht.eventually (b.nearby h)).mono fun t h => by rwa [add_sub_cancel] at h

theorem analytic (g : Placement G j U d k) (h : b.Good θ) (hθ : θ ∈ Ioo 0 π) :
    AnalyticAt ℝ (fun t => j (point b d w t).wave) θ := by
  obtain ⟨r,hr,hb,hr'⟩ := (((show ∀ᶠ t in 𝓝[>] θ, θ < t from self_mem_nhdsWithin)).and
    (((near h).and (eventually_lt_nhds hθ.2)).filter_mono nhdsWithin_le_nhds)).exists
  change θ < r at hr
  obtain ⟨F,hd,hc,hB,hx,_⟩ := b.reach d.tilts hb ⟨hθ.1.trans hr,hr'⟩ g.angular
  let T := (Disk.shiftKeeps d.conformal (-w)).symm.act.toContinuousLinearMap
  let L := j.toContinuousLinearMap.comp (T.comp (ContinuousLinearMap.adjoint j.toContinuousLinearMap))
  have he (x : space Q) : L (j x) = j (T x) := by
    have hh : ContinuousLinearMap.adjoint j.toContinuousLinearMap (j x) = x := by
      apply ext_inner_right ℂ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact j.inner_map_map x y
    change j (T (ContinuousLinearMap.adjoint j.toContinuousLinearMap (j x))) = _
    rw [hh]
  let D := {z : ℂ | 0 < z.im ∧ z.im < r}
  have ho : IsOpen D := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have hf := hd.analyticOnNhd ho ((θ:ℂ)*Complex.I) (by simpa [D] using And.intro hθ.1 hr)
  have ht : AnalyticAt ℝ (fun t : ℝ => (t:ℂ)*Complex.I) θ :=
    (Complex.ofRealCLM.analyticAt θ).mul analyticAt_const
  have hL := ((L.restrictScalars ℝ).analyticAt _).comp ((hf.restrictScalars (𝕜 := ℝ)).comp (f := fun t : ℝ => (t:ℂ)*Complex.I) ht)
  refine hL.congr ?_
  filter_upwards [near h,eventually_gt_nhds hθ.1,eventually_lt_nhds hr] with t hg ht hu
  have hv := Reach.value hd hc hB hx
    (b.reach d.tilts hg ⟨ht,hu.trans hr'⟩ g.angular) ht hu.le 0
  rw [Complex.ofReal_zero,zero_add,motion_zero] at hv
  change L (F ((t:ℂ)*Complex.I)) = _
  rw [hv,he,point_eq hg,Scalar.Test.offset_wave]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc
end
