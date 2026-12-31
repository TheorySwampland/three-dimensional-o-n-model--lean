module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Panel.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Supply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A single magnetic point tested on a distant spin wall.
The averaging step uses the exact posterior plan of the
translation experiment at its physical grid size. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Mesh.Root (Nets)
open Response.Annulus (charge)
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External
open Equator.Trace.Source.Local.Report.External.Shell (Panel Equipped)
open scoped Topology

variable {ν : Grid.Law} {α κ A D β P K : ℝ} {k n : ℕ}

theorem comparison (hP : 0 < P) (hβ : 0 < β) :
    ∀ᶠ M : ℝ in atTop, ∀ {N : Nets} {b : Bool} {W : Grid.Window} {z : Spacing → Spacing}
      {n L r : ℕ} {h A D K : ℝ} {B : Stokes.Potential} {X : Observable}
      {x v : Fin 1 → Point 2} {R : Finset Site},
      M = depth A h → Response.Root.Scale n A h → 16*n ≤ r →
      N.length b = n*h → N.Comparable →
      Rigid.More.Estimated 1 N b ν W M (charge P β M) →
      Equipped ν W z N.k 1 n h M 3 D L → Supported B 2 →
      Region B x v n (h*M) R → R ⊆ box (3*n) → (∀ i, ‖x i‖ ≤ 3) →
      0 < K → (∀ i j k, k ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ k (B i j) y‖ ≤ K) →
      WallTest r X → Continuous X → ∀ l : Fin 1 → Fin 2,
      |drift ν z n h x v l X - pairing N ν W n h M B R (X * product z (mesh n) h x l)| ≤
        centerPrice W N.k 1 3 h K β M := by
  filter_upwards [panel_mean P hβ]
    with M hm N b W z n L r h A D K B X x v R hM hs hr hℓ hc he hq ho hg hR hx hK ha hw ht l
  subst M
  let M := depth A h
  let Y := X * product z (mesh n) h x l
  let C := drift ν z n h x v l X
  have hν := hq.setting.schedule.control.free
  have hv := Stokes.regular B hK (fun i j => ha i j 3 (by decide))
    (fun i j => ha i j 4 le_rfl)
  have hy : Continuous Y := ht.mul (continuous_product z (mesh n) h x l)
  obtain ⟨hi,hval⟩ := External.record hs hν hℓ W hv R hy
  let F := fun w => C - recorded N b ν W n h M B R Y w
  have hh : Integrable F Nets.law.toMeasure := (integrable_const C).sub hi
  have hF : (∫ w, F w ∂Nets.law.toMeasure) = C - pairing N ν W n h M B R Y := by
    unfold F
    rw [integral_sub (integrable_const C) hi,integral_const,probReal_univ,one_smul,hval]
  change |C - pairing N ν W n h M B R Y| ≤ _
  rw [← hF]
  refine abs_integral_le_integral_abs.trans (Annulus.resample (b := b) hh.abs ?_)
  intro w h₀ h₁
  let s : Panel := ⟨N,b,w,ν,W,z,n,h,M,3,1,x,charge P β M⟩
  have hs' : s.Valid :=
    ⟨hν,hs.positive,hs.spacing,hℓ,hq.large,by
      change h * depth A h ≤ _
      linarith only [hs.small],h₀,hc,hq.positive,hx,
      (Annulus.charge_pos hP hs.depth β).le,he⟩
  have hu : s.Available D L := ⟨hs',hq.setting,hq.motion,hq.localBound,hq.scope⟩
  have hd : (3:ℝ) = ((3*n:ℕ):ℝ)/n := by
    have hn := hs.positive
    push_cast
    field_simp
  exact hm rfl hq.size (by norm_num : (3:ℝ) ≤ 4) hr hu (hs'.domain hd hR hg)
    (fun i j y hy => ho i j y (le_trans (by norm_num : (2:ℝ) ≤ 3) hy)) hK ha hw ht l h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
