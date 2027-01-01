module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Phase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! After subtraction of the diagonal energy only the two exterior legs contribute. -/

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

open Quarter (Pairs test)
open Read.Mix (direction norm_direction)
open scoped ComplexConjugate
variable {r : Cyclic D Ω} {t : Cyclic D.commutant Ω} {l y : H} {α : ℂ}

variable {F : H → ℝ}

omit [CompleteSpace H] in
theorem start (hΩ : ‖Ω‖ = 1) (hu : U Ω = Ω) :
    Scalar.center Ω U Ω = 0 := by
  rw [Scalar.center_apply,hu,inner_self_eq_norm_sq_to_K,hΩ,← two_smul ℂ Ω,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  simp

theorem expand (hΩ : ‖Ω‖ = 1) (hu : U Ω = Ω) (hb : conjugate U B = B) (hx : x ≠ 0)
    (he : ∀ x a, ‖x‖ = 1 → Pairs u v x a 1 → F x = (⟪y,a⟫_ℂ).re)
    (hf : F (U (direction x)) = F (direction x)) (h : Pairs u v x z 1) :
    ‖x‖^2 * (F (direction x) - F Ω) = (⟪y,Scalar.center Ω U z⟫_ℂ).re := by
  have hp := Origin.scaled h ‖x‖⁻¹
  rw [Complex.ofReal_inv] at hp
  rw [direction,Match.centered hp (norm_direction hx) hΩ hu hb he hf,map_smul,inner_smul_right,
    ← Complex.ofReal_inv,← Complex.ofReal_pow,Complex.re_ofReal_mul,inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]

theorem energy (hΩ : ‖Ω‖ = 1) (hu : U Ω = Ω) (hb : conjugate U B = B)
    (hx : ‖x‖ = 1) (hα : ‖α‖ ≤ 1/2)
    (he : ∀ x a, ‖x‖ = 1 → Pairs u v x a 1 → F x = (⟪y,a⟫_ℂ).re)
    (hf : ∀ x, ‖x‖ = 1 → F (U x) = F x) (h : Pairs u v x z 1) (hl : Leg u v x l) :
    let X := Ω + α • x
    |F (direction X) - F Ω| ≤ 4 * (‖y‖ * ‖Scalar.center Ω U l‖ + |F x - F Ω|) := by
  let X := Ω + α • x
  have hn : 1/2 ≤ ‖X‖ := lower hΩ hx hα
  have hp : X ≠ 0 := norm_pos_iff.mp (by linarith only [hn])
  have he' := expand hΩ hu hb hp he (hf _ (norm_direction hp)) (Cross.perturb hl h α)
  rw [map_add,map_add,map_add,start hΩ hu,zero_add,map_smul,map_smul,map_smul,inner_add_right,
    inner_smul_right,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.add_re,Complex.re_ofReal_mul,← Match.centered h hx hΩ hu hb he (hf _ hx)] at he'
  have hb' : ‖α • Scalar.center Ω U l + conj α • Scalar.center Ω U (polar (standard u v) l)‖ ≤
      ‖Scalar.center Ω U l‖ := by
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Complex.norm_conj,reflected u v hb hu]
    nlinarith only [mul_le_mul_of_nonneg_right hα (norm_nonneg (Scalar.center Ω U l))]
  have hd := (Complex.abs_re_le_norm (⟪y,_⟫_ℂ)).trans
    ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg y)))
  have hk := congrArg abs he'
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at hk
  have hh := hk.le.trans ((abs_add_le ..).trans (add_le_add hd (show
      |‖α‖^2 * (F x - F Ω)| ≤ |F x - F Ω| by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) (by linarith only [hα])))))
  have hn' : (1:ℝ)/4 ≤ ‖X‖^2 := by nlinarith only [hn]
  change |F (direction X) - F Ω| ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_right hn' (abs_nonneg (F (direction X) - F Ω))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark
end
