module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Average

/-! From the annular estimate and the actual finite rotation
schedule to the Ward inequality, with no posterior terms left. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)

namespace Shell

open Response
open Selection.Observation.Estimate.Discrete.Change

open Filter
open Response.Annulus (charge)

structure Equipped (ν : Grid.Law) (W : Grid.Window) (z : Spacing → Spacing) (k m n : ℕ)
    (h M d D : ℝ) (L : ℕ) : Prop where
  setting : Chain.Marked.Setting ν W z k n h D L
  motion : Response.Probe.MotionAt L
  localBound : localSize k m M ≤ L
  scope : 2 * Price.span d ≤ Real.exp L / 32
  large : 524288 ≤ M
  size : M ≤ L
  positive : 0 < d

theorem comparison {β P : ℝ} (hP : 0 < P) (hβ : 0 < β) :
    ∀ᶠ M in atTop, ∀ {N : Nets} {b : Bool} {ν : Grid.Law} {W : Grid.Window}
      {z : Spacing → Spacing} {m n L H : ℕ} {h κ d D K : ℝ}
      {x v : Fin m → Point 2} {A : Stokes.Potential} {R : Finset Site},
      M = depth κ h → Response.Root.Scale n κ h → d = (H : ℝ) / n →
      N.length b = n * h → N.Comparable →
      Rigid.More.Estimated m N b ν W M (charge P β M) →
      Equipped ν W z N.k m n h M d D L →
      Region A x v n (h*M) R → R ⊆ box H → (∀ i, ‖x i‖ ≤ d) → Supported A d →
      0 < K → (∀ i j k, k ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ k (A i j) y‖ ≤ K) →
      ∀ l : Fin m → Fin 2,
        |drift ν z n h x v l - pairing N ν W n h M A R (product z (mesh n) h x l)| ≤
          price W N.k m d h K β M := by
  filter_upwards [average P hβ] with M hm N b ν W z m n L H h κ d D K x v A R
    hM hs hd hℓ hc he hq hg hR hx ho hK ha l
  subst M
  let M := depth κ h
  let X := product z (mesh n) h x l
  let C := drift ν z n h x v l
  have hν := hq.setting.schedule.control.free
  have hv := Stokes.regular A hK (fun i j => ha i j 3 (by decide))
    (fun i j => ha i j 4 le_rfl)
  obtain ⟨hi,hr⟩ := External.record hs hν hℓ W hv R (continuous_product z (mesh n) h x l)
  let F := fun w => C - recorded N b ν W n h M A R X w
  have ht : Integrable F Nets.law.toMeasure := (integrable_const C).sub hi
  have hF : (∫ w, F w ∂Nets.law.toMeasure) = C - pairing N ν W n h M A R X := by
    unfold F
    rw [integral_sub (integrable_const C) hi, integral_const, probReal_univ, one_smul, hr]
  change |C - pairing N ν W n h M A R X| ≤ _
  rw [← hF]
  refine abs_integral_le_integral_abs.trans ?_
  refine Annulus.resample (b := b) ht.abs ?_
  intro w hw hw'
  let s : Panel := ⟨N,b,w,ν,W,z,n,h,M,d,m,x,charge P β M⟩
  have hs' : s.Valid :=
    ⟨hν, hs.positive, hs.spacing, hℓ, hq.large, by
      change h * depth κ h ≤ _
      linarith only [hs.small], hw, hc, hq.positive, hx,
      (Annulus.charge_pos hP hs.depth β).le, he⟩
  have hu : s.Available D L := ⟨hs', hq.setting, hq.motion, hq.localBound, hq.scope⟩
  exact hm rfl hq.size hu (hs'.domain hd hR hg) ho hK ha l hw'

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
