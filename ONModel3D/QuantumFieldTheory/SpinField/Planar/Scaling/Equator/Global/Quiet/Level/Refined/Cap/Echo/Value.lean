module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Tangent.Compact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Recover the complex vacuum row by four normalized perturbations of the magnetic probe. -/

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

def weight (F : H → ℝ) (x : H) := ‖x‖^2 * F (direction x)

def value (F : H → ℝ) (Ω x : H) : ℂ :=
  ((Local.response (weight F) Ω (((1:ℂ)/2) • x) : ℝ) : ℂ) -
    Complex.I * (Local.response (weight F) Ω ((Complex.I/2) • x) : ℂ)

theorem read (h : Quest.Value u v K F y) (hp : Pairs u v x z 1) (hz : z ∈ K) :
    (weight F x : ℂ) = ⟪y,z⟫_ℂ := by
  by_cases hx : x = 0
  · subst x
    have he : z = 0 := by
      apply Nest.unique (r := u) (t := v)
      intro Y hY
      rw [← inner_conj_symm,← hp Y hY,UniqueCFT.Entropy.PulseWord.Algebra.expect_apply,
        inner_zero_left,mul_zero,map_zero,inner_zero_left]
    simp [weight,he]
  have hh := Origin.scaled hp ‖x‖⁻¹
  rw [Complex.ofReal_inv] at hh
  rw [weight,direction,Complex.ofReal_mul,Complex.ofReal_pow,← h _ _ hh (norm_direction hx)
    (K.smul_mem _ hz),inner_smul_right,inv_pow,mul_inv_cancel_left₀]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))

theorem recover (h : Quest.Value u v K F y) (hK : Ω ∈ K)
    (hl : Leg u v x l) (ha : l ∈ K) (hb : polar (standard u v) l ∈ K)
    (hx : Cross.Matches u v K x) : 2 * value F Ω x = ⟪y,l⟫_ℂ := by
  obtain ⟨z,hz,hp⟩ := hx
  have he (r : ℂ) := read h (Cross.perturb hl hp r)
    (K.add_mem (K.add_mem (K.add_mem hK (K.smul_mem r ha)) (K.smul_mem _ hb)) (K.smul_mem _ hz))
  have hh (r : ℂ) : (Local.response (weight F) Ω (r • x) : ℂ) =
      (r * ⟪y,l⟫_ℂ + conj r * ⟪y,polar (standard u v) l⟫_ℂ)/2 := by
    rw [Local.response,sub_eq_add_neg Ω,← neg_smul,Complex.ofReal_div,Complex.ofReal_sub,
      Complex.ofReal_ofNat,he,he]
    simp only [inner_add_right,inner_smul_right,map_neg]
    ring
  rw [value,hh,hh,map_div₀,map_div₀,map_one,map_ofNat,Complex.conj_I]
  linear_combination (⟪y,polar (standard u v) l⟫_ℂ/2 - ⟪y,l⟫_ℂ/2) * Complex.I_sq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Echo
end
