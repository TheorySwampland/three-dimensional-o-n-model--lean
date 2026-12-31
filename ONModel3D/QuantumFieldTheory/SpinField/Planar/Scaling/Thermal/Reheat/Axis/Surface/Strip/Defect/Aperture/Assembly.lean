module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Neutral

/-! The slit estimate with the same angular temperature on both faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Lower.Duality
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Pressure.Thermal.Joint (state Compatible ports)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

set_option synthInstance.maxSize 1024

variable {X Y Z P : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
  (d : Double X) (e : Double Y) (f : Fin 2 → Z → Z) (E : d.Site ⊕ e.Site ≃ Z) (n : ℕ)

namespace Side

variable [Fintype P] [DecidableEq P]

/-- The half path for one vertical insertion at a specified time. -/
def line (b k : ℕ) (q : P ≃ (Fin b → d.Ports n 1)) (U : Spins d n)
    (t : ℕ) (z : P × Still d n b k) : Spins d n :=
  walk (capMatrix β d n) (sliceMatrix β d n) (mark (step β d n) U t)
    (schedule (d.Ports n 1) (d.Ports n 0) b k q z)

/-- The weighted interior with the entire signed filter applied. -/
def interior (b k : ℕ) (q : P ≃ (Fin b → d.Ports n 1))
    (w : Matrix P P ℝ) (read : d.SpinTable n → d.SpinTable n → ℂ)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) :=
  let U := loaded β d n read
  let W := withIdle (Still d n b k) w
  paired (W ⊗ₖ W) (response (line β d n b k q U) (line β d n b k q Uᵀ) p m L)

/-- The unmarked real half-time exterior transfer. -/
def emptyPanel (b k : ℕ) (q : P ≃ (Fin b → d.Ports n 1)) (w : Matrix P P ℝ) :=
  panel (Strip.Board.Double.layer β d n) (Layer.link (Strip.Board.Layer.legs β n) (Strip.Board.Double.diagonal β d n)) b k q w

variable {d e f E n} {γ : ∀ j, d.Cut j ≃ e.Cut j} {b k : ℕ}

set_option maxHeartbeats 2400000 in
/-- Exact slit estimate on two complementary doubled boards. The exterior
depends on the weight and the lattice geometry alone. -/
theorem trial_le (h : Compatible d e f E γ)
    (q : P ≃ (Fin b → d.Ports n 1)) (q' : P ≃ (Fin b → e.Ports n 1))
    (he : ∀ z i, q' z i = (γ 1).arrowCongr (Equiv.refl (Angular.Bits n)) (q z i))
    (M : Matrix (d.SpinTable n × e.SpinTable n) (d.SpinTable n × e.SpinTable n) ℂ)
    (N : Spins e n) (hc : Commute M ((1 : Spins d n) ⊗ₖ N)) (hN : ‖N‖ ≤ 1)
    (read : d.SpinTable n → d.SpinTable n → ℂ)
    (hM : ∀ u v, full β d e f E n u v * read u.1 v.1 = (M * full β d e f E n) u v)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) (hL : 100*m < L)
    (hl : k+b+k+1 = 2*L) (w : Matrix P P ℝ) (hw : w.PosDef) :
    let V := emptyPanel β e n b k q' w⁻¹
    ‖trial (full β d e f E n) M ((1 : Spins d n) ⊗ₖ N) p m L‖^2 ≤
      ‖interior β d n b k q w read p m L‖ * ‖V * Vᵀ‖ := by
  intro V
  let u := (γ 1).arrowCongr (Equiv.refl (Angular.Bits n))
  let v := (γ 0).arrowCongr (Equiv.refl (Angular.Bits n))
  let r := changeIdle u v b k
  let σ := (Equiv.refl P).prodCongr r
  let α := schedule (d.Ports n 1) (d.Ports n 0) b k q
  let outerSchedule := σ.trans (schedule (e.Ports n 1) (e.Ports n 0) b k q')
  let T (z : P × Still d n b k) := (half (Strip.Board.Double.layer β e n) (tip β e n) b k q' (σ z)).map Complex.ofReal
  let W := withIdle (Still d n b k) w
  have hT (z : P × Still d n b k) : (T z)ᴴ = (T z)ᵀ := by
    ext i j
    simp only [T,conjTranspose_apply,Matrix.map_apply,Complex.star_def,Complex.conj_ofReal,
      transpose_apply]
  have hpair : ‖paired W⁻¹ T * (paired W⁻¹ T)ᴴ‖ = ‖V*Vᵀ‖ :=
    inactive_norm (Strip.Board.Double.layer β e n) (tip β e n) _ b k q' w r (tip_eq β e n)
  rw [← hpair]
  exact slit (capMatrix β d n) (sliceMatrix β d n) (capMatrix β e n) (sliceMatrix β e n)
    (border β d e f E n) (ports n γ) (ports n γ) (cap_glue β h n) (slice_glue β h n)
    α outerSchedule (change_schedule u v b k q q' he)
    (step β d n) (loaded β d n read) (step β e n) (full β d e f E n) M N (full_symm ..) hc
    (from_vertical ..) (from_read β read _ hM) (from_read_reverse β read _ hM)
    T (fun z => bare_eq β e n b k q' (σ z)) hT p m L hL hl W (withIdle_pos _ hw) hN

end Side


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end
