module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Gain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The centered exterior leg and its reflected partner have identical norm. -/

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

theorem dual (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (a : H)
    {Y : H →L[ℂ] H} (hy : Y ∈ B) :
    ⟪polar (standard u v) a,test u v Y (π/2)⟫_ℂ = ⟪test u v (star Y) (π/2),a⟫_ℂ := by
  rw [Cross.star_test u v hy]
  have he : ⟪polar (standard u v) a,polar (standard u v) (polar (standard u v) (test u v Y (π/2)))⟫_ℂ =
      ⟪polar (standard u v) (test u v Y (π/2)),a⟫_ℂ := conjugation_inner _ _ _
  rwa [polar_twice] at he

theorem intertwine (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hb : conjugate U B = B) (hu : U Ω = Ω) (a : H) :
    polar (standard u v) (U a) = U (polar (standard u v) a) := by
  refine Nest.unique (r := u) (t := v) fun Y hy => ?_
  let X := U.conjStarAlgEquiv.symm Y
  have hx : X ∈ B := UniqueCFT.Geometry.Wedge.mem_conjugate.mp
    (show Y ∈ conjugate U B from hb.symm ▸ hy)
  have he : U.conjStarAlgEquiv X = Y := U.conjStarAlgEquiv.apply_symm_apply _
  rw [dual u v _ hy,← he,← map_star,← Scalar.test_move u v u v hb hu hx,
    ← Scalar.test_move u v u v hb hu (star_mem hx),U.inner_map_map,U.inner_map_map,
    dual u v _ hx]

theorem reflected (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hb : conjugate U B = B) (hu : U Ω = Ω) (a : H) :
    ‖Scalar.center Ω U (polar (standard u v) a)‖ = ‖Scalar.center Ω U a‖ := by
  have hΩ := Cross.star_test u v (one_mem B)
  rw [star_one,Scalar.test_one] at hΩ
  have he : ⟪Ω,polar (standard u v) a⟫_ℂ = conj ⟪Ω,a⟫_ℂ := by
    rw [inner_conj_symm]
    have hk : ⟪polar (standard u v) Ω,polar (standard u v) a⟫_ℂ = ⟪a,Ω⟫_ℂ := conjugation_inner _ _ _
    rwa [← hΩ] at hk
  rw [← (polar (standard u v)).norm_map (Scalar.center Ω U a),
    Scalar.center_apply,Scalar.center_apply,map_sub,map_smulₛₗ,map_add,map_smulₛₗ,
    intertwine u v hb hu,← hΩ,he]
  rw [map_inv₀,map_ofNat]

theorem drop (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (h : Leg u v x l) : Leg r t x (Nest.restrict hi r t u v l) := by
  intro Y hy
  rw [← inner_conj_symm,← Nest.read hi r t u v l Y hy,inner_conj_symm,h _ (hi hy)]

theorem scale (h : Data u v K x C) (a : ℝ) (ha : |a| ≤ 1) :
    Data u v K ((a:ℂ) • x) C := by
  obtain ⟨⟨z,hz,hp⟩,l,hl,hn,he⟩ := h
  refine ⟨⟨_,K.smul_mem _ hz,Origin.scaled hp a⟩,(a:ℂ) • l,K.smul_mem _ hl,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hn
  intro Y hy
  rw [inner_smul_right,he _ hy,map_smul,inner_smul_right]

omit [CompleteSpace H] in
theorem lower (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hα : ‖α‖ ≤ 1/2) :
    1/2 ≤ ‖Ω + α • x‖ := by
  have hn := norm_sub_norm_le Ω (-(α • x))
  rw [sub_neg_eq_add,norm_neg,norm_smul,hx,hΩ] at hn
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark
end
