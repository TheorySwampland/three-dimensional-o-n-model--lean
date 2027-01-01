module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The quarter test of the vacuum leg transforms by the same motion as the diagonal coefficient. -/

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

structure Data (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (K : Submodule ℂ H)
    (x : H) (C : ℝ) : Prop where
  match_state : Cross.Matches u v K x
  linear : ∃ a ∈ K, ‖a‖ ≤ C ∧ Leg u v x a

theorem pull (r : Cyclic D Ω) (t : Cyclic D.commutant Ω) {S : Set H}
    (hm : conjugate V D = B) (hv : Acts S Ω U V)
    (h : Data u v (generated S) (V x) C) : Data r t (generated S) x C := by
  refine ⟨Origin.pull r t hm hv h.match_state,?_⟩
  obtain ⟨a,ha,hn,hl⟩ := h.linear
  have ht := Scalar.map_generated (K := generated S)
    V.symm.toContinuousLinearEquiv.toContinuousLinearMap isClosed_closure
    (fun _ he => Scalar.basic (hv.inverse.maps he)) ha
  refine ⟨V.symm a,ht,(V.symm.norm_map _).trans_le hn,fun A hA => ?_⟩
  have hh : V.conjStarAlgEquiv A ∈ B := by
    rw [← hm]
    exact UniqueCFT.Geometry.Wedge.mem_conjugate.mpr
      (by rw [V.conjStarAlgEquiv.symm_apply_apply]; exact hA)
  have he := hl _ hh
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,V.symm_apply_apply,
    ← Scalar.test_move r t u v hm hv.fixed hA] at he
  rw [← V.inner_map_map (Quarter.test r t A (π/2)) (V.symm a),V.apply_symm_apply,he,
    ← V.inner_map_map Ω (A x),hv.fixed]

theorem turn (he : AngleReach j (standard u v) d.tilts)
    (h : b.Good (-(π/2))) :
    Leg u v (j b.wave) (j (b.turn d.tilts h).wave) := by
  intro Y hY
  rw [Scalar.quarter _ he hY (b.upright d.tilts h),b.back,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

theorem bound (d : Scalar.Law Q c Δ) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (h : Upper (3-Δ) A a.f) (hA : 0 < A) :
    ‖a.wave‖ ≤ Quarter.bound (A*prepareScale Δ) := by
  have hx : MemLp (fun z => exp (Level.reading d.unit a.f z)) 2 Q.toMeasure :=
    a.finite.ae_eq ((reading_ae d.unit _).symm.fun_comp exp)
  have ht := (Fast.reads d a h).control hΔ d.regular h hA
  have hh := Quarter.norm_bound (mul_pos hA (prepareScale_pos Δ)) ht hx
  rw [expVector_congr hx a.finite (reading_ae d.unit _)] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark
end
