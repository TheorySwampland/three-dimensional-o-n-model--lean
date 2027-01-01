module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Move
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An exterior compact probe becomes a quarter turn of another compact probe in the half-plane chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark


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
    {d : Scalar.Law Q c Δ} {a b : Test Q c} {w : ℂ}

open Metric
open Fast (vector)
open Scalar (generators generated Acts)
open Cap.Cross (Leg)
open Disk (pole circle_pos)

variable {B D : VonNeumannAlgebra H} {Ω x z : H} {V : Motion H} {K : Submodule ℂ H} {C : ℝ}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
local notation "L" => generated (generators j c)

def inverted (d : Scalar.Law Q c Δ) (a : Test Q c) (w : ℂ) (hR : 0 < R) :=
  (a.offset d.conformal w).circle d (pole R) (circle_pos hR)

theorem density (d : Scalar.Law Q c Δ) (a : Test Q c) (w : ℂ) (hR : 0 < R) :
    ⇑(inverted d a w hR).f = Focus.source R (3-Δ) (Relocate.moved w a.f) := by
  let b := a.offset d.conformal w
  funext x
  by_cases hx : x ∈ future
  · change Disk.circleTest Δ (pole R) (circle_pos hR) b.f x = _
    rw [Disk.circleTest_apply _ _ _ b.inside,Focus.source,Inversion.density_eq _ _ _ _ _ hx]
    exact congrArg (fun t => _ * t) (Relocate.shift_apply ..)
  rw [Focus.source,Inversion.density,indicator_of_notMem hx]
  exact image_eq_zero_of_notMem_tsupport fun h => hx ((inverted d a w hR).upper x h)

theorem good (d : Scalar.Law Q c Δ) (hR : 0 < R)
    (ho : Focus.Outside R (Relocate.moved w a.f)) :
    (inverted d a w hR).Good (-(π/2)) := by
  let b := inverted d a w hR
  have hs : tsupport ⇑b.f ⊆ {x : Point 2 | x 2 ≤ -(R/2)} := by
    refine closure_minimal ?_ (isClosed_le (continuous_apply 2) continuous_const)
    intro x hx
    have hh := b.upper _ (subset_closure hx)
    refine Focus.gap (d := 3-Δ) hR ho hh ?_
    rw [← density d _ _ hR]
    exact hx
  intro x hx
  have he : x 2 ≤ -(R/2) := hs hx
  simp only [tiltMatrix_zero,cos_neg,cos_pi_div_two,sin_neg,sin_pi_div_two,zero_mul]
  linarith only [he,hR]

theorem upper (d : Scalar.Law Q c Δ) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (hR : 0 < R) (hA : 0 < A) (N : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℂ), ‖w‖ ≤ N → ∀ a : Test Q c, Upper (3-Δ) A a.f →
      ∀ h : (inverted d a w hR).Good (-(π/2)),
        Upper (3-Δ) C ((inverted d a w hR).turn d.tilts h).f := by
  have hd : 0 ≤ 3-Δ := by linarith only [hΔ.2]
  have hp : 0 < Relocate.coefficient N A (3-Δ) := by unfold Relocate.coefficient; positivity
  have hi := zero_lt_one.trans_le (Inversion.one_le_increase (pole R) (sqrt 2*R) (3-Δ))
  refine ⟨_,mul_pos hp hi,fun w hw a ha h => ?_⟩
  let b := (inverted d a w hR).turn d.tilts h
  refine ⟨(b.f.smooth ⊤).contDiffOn,b.positive,fun x => ?_⟩
  have he := Focus.upper hR hd (Relocate.upper hw hd ha hA.le) hp.le
  rw [← density d a w hR] at he
  have hh := he.le (tiltMatrix (-(-(π/2))) *ᵥ x)
  rw [Arc.weight] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark
end
