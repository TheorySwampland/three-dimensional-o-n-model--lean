module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Value
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the same four probes on either side of the disk. The relative entropy correction has zero vacuum derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Echo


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

open Quarter (Pairs test)
open Read.Mix (direction norm_direction)
open scoped ComplexConjugate
variable {r : Cyclic D Ω} {t : Cyclic D.commutant Ω} {l y : H} {α : ℂ}

open Cap.Mark (Data trial)
variable {F J : H → ℝ}

open Cap.Window (innerForm outerForm)
variable {κ b₀ δ i o : ℝ} {p₀ : ℂ} {M : Set ℂ → VonNeumannAlgebra H} {d₀ : ℕ → ℝ}

theorem recover_weight {P Q R : VonNeumannAlgebra H} (hp : x ≠ 0) :
    weight (Window.form P Q R M Ω κ d₀ p₀ b₀ i o) x =
      Window.form P Q R M Ω κ d₀ p₀ b₀ i o x := by
  have h := norm_pos_iff.mpr hp
  have ht := inv_pos.mpr h
  rw [weight,direction,← Complex.ofReal_inv,Window.form,Label.scale _ _ _ ht,
    Window.mass_scale ht,← mul_add,inv_pow,mul_inv_cancel_left₀ (pow_ne_zero _ h.ne')]
  rfl

theorem small {P Q R : VonNeumannAlgebra H} (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hα : ‖α‖ ≤ 1/2) :
    Local.response (weight (Window.form P Q R M Ω κ d₀ p₀ b₀ i o)) Ω (α • x) =
      Local.response (Window.form P Q R M Ω κ d₀ p₀ b₀ i o) Ω (α • x) := by
  have h₁ := Mark.lower hΩ hx hα
  have h₂ := Mark.lower hΩ hx (show ‖-α‖ ≤ 1/2 by rwa [norm_neg])
  rw [neg_smul,← sub_eq_add_neg] at h₂
  rw [Local.response,Local.response,recover_weight (norm_pos_iff.mp (by linarith only [h₁])),
    recover_weight (norm_pos_iff.mp (by linarith only [h₂]))]

local notation "W" => placed (planeNet G.net) s

theorem same [TopologicalSpace.SeparableSpace H] (m : Refined.Surface.State G y s)
    (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1) (h : Pair W κ p₀ b₀ δ i o)
    (hx : ‖x‖ = 1) (he : Tangent.Both (W (ball p₀ i)) (W (ball p₀ o)) x G.vacuum)
    (l : ℕ → ℝ) :
    value (innerForm W G.vacuum κ l p₀ b₀ i o) G.vacuum x =
      value (outerForm W G.vacuum κ l p₀ b₀ i o) G.vacuum x := by
  have hh (a : ℂ) (ha : ‖a‖ ≤ 1/2) :
      Local.response (weight (innerForm W G.vacuum κ l p₀ b₀ i o)) G.vacuum (a • x) =
        Local.response (weight (outerForm W G.vacuum κ l p₀ b₀ i o)) G.vacuum (a • x) := by
    unfold innerForm outerForm
    rw [small hΩ hx ha,small hΩ hx ha]
    exact Tangent.agree m hr hΩ h (he.smul a) l
  rw [value,value,hh _ (by norm_num : ‖(1:ℂ)/2‖ ≤ 1/2),
    hh _ (by norm_num : ‖Complex.I/2‖ ≤ 1/2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Echo
end
