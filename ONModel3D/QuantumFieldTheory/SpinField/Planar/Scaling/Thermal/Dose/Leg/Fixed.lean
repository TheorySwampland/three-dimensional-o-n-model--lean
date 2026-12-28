module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Invariance

/-! The low band on the first-color word space is the magnetic
line. Its rotation character is trivial because every angle is
twice another angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}
    (h : Geometry K Δ) (hs : realSpan K Δ ≤ sector Δ (Magnet.state K Δ 0))
include h hs

theorem real_low (hx : x ∈ realSpan K Δ) (hy : x ∈ Band (magneticExtension K) Δ Δ) :
    x = ⟪x,Magnet.state K Δ 0⟫_ℝ • Magnet.state K Δ 0 := by
  let a := Magnet.state K Δ 0
  have hr : x - ⟪x,a⟫_ℝ • a ∈ (Band (magneticExtension K) Δ Δ)ᗮ := hs hx
  have hm := (Band _ _ _).sub_mem hy (Submodule.smul_mem _ ⟪x,a⟫_ℝ (h.eigen 0).band)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hr _ hm))

theorem turn_fixed (hij : i ≠ j) (θ : ℝ) :
    turn (magneticExtension K) Δ i j θ (Magnet.state K Δ 0) = Magnet.state K Δ 0 := by
  let a := Magnet.state K Δ 0
  let U := turn (magneticExtension K) Δ i j (θ/2)
  have hu : ∀ x ∈ realSpan K Δ, U x ∈ realSpan K Δ := by
    refine real_map _ ?_
    intro b hb
    unfold U
    rw [vector_eq_state,turn_state h.conformal hij _ _ b.good]
    exact real_state hb _
  have he := real_low h hs (hu a (real_center h)) ((h.eigen 0).turn
    h.conformal h.bounded hij (θ/2)).band
  have ha : ⟪a,a⟫_ℝ = 1 := (orthonormal_iff_ite.mp h.orthonormal 0 0).trans (ite_eq_left rfl)
  have hc : ⟪U a,a⟫_ℝ * ⟪U a,a⟫_ℝ = 1 := by
    have hp : ⟪U a,U a⟫_ℝ = 1 := (turn_inner h.conformal hij _ _ _).trans ha
    rw [he,real_inner_smul_left,real_inner_smul_right,ha,mul_one] at hp
    exact hp
  rw [← add_halves θ,turn_add h.conformal hij]
  change U (U a) = a
  calc
    U (U a) = U (⟪U a,a⟫_ℝ • a) := congrArg U he
    _ = ⟪U a,a⟫_ℝ • (⟪U a,a⟫_ℝ • a) := (map_smul _ _ _).trans
      (congrArg (⟪U a,a⟫_ℝ • ·) he)
    _ = a := by rw [smul_smul,hc,one_smul]

theorem lowering_scalar (hx : x ∈ realSpan K Δ) (he : Eigen (magneticExtension K) Δ d x)
    (hd : d ≤ Δ + 1) (i : Fin 3) :
    ∃ c : ℝ, Lowers i x (c • Magnet.state K Δ 0) := by
  obtain ⟨z,hz,hl⟩ := band_lowers h.conformal h.bounded he.band i
  have hm := real_low h hs (h.low_mem hx he hl)
    (band_mono (by linarith only [hd] : d - 1 ≤ Δ) hz)
  exact ⟨⟪z,Magnet.state K Δ 0⟫_ℝ,by rwa [← hm]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
