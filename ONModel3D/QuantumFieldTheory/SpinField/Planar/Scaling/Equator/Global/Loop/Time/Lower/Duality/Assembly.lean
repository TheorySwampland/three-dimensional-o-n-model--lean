module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Bare

/-! Split a genuine angular transfer at the weighted interior and exterior boards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix
open Light.Slab
open NonGaussian (betaChi)
open Recovery.Plane.Balance.Heat.Board
open Recovery.Plane.Pressure.Thermal.Joint (state Compatible ports state_vertical)
open scoped Classical Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

variable {X Y Z P : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
  (d : Double X) (e : Double Y) (f : Fin 2 → Z → Z) (E : d.Site ⊕ e.Site ≃ Z) (n : ℕ)

namespace Side

variable [Fintype P] [DecidableEq P]

/-- The half path for one vertical insertion at a specified time. -/
def line (b k : ℕ) (q : P ≃ (Fin b → d.Ports n 1)) (U : Spins d n)
    (t : ℕ) (z : P × Still d n b k) : Spins d n :=
  walk (capMatrix d n) (sliceMatrix d n) (mark (step d n) U t)
    (schedule (d.Ports n 1) (d.Ports n 0) b k q z)

/-- The weighted interior with the entire signed filter applied. -/
def interior (b k : ℕ) (q : P ≃ (Fin b → d.Ports n 1))
    (w : Matrix P P ℝ) (read : d.SpinTable n → d.SpinTable n → ℂ)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) :=
  let U := loaded d n read
  let W := withIdle (Still d n b k) w
  paired (W ⊗ₖ W) (response (line d n b k q U) (line d n b k q Uᵀ) p m L)

/-- The unmarked real half-time exterior transfer. -/
def emptyPanel (b k : ℕ) (q : P ≃ (Fin b → d.Ports n 1)) (w : Matrix P P ℝ) :=
  panel (d.layer n) (Layer.link (Layer.legs n) (d.diagonal n)) b k q w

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
    (hM : ∀ u v, full d e f E n u v * read u.1 v.1 = (M * full d e f E n) u v)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) (m L : ℕ) (hL : 100*m < L)
    (hl : k+b+k+1 = 2*L) (w : Matrix P P ℝ) (hw : w.PosDef) :
    let V := emptyPanel e n b k q' w⁻¹
    ‖trial (full d e f E n) M ((1 : Spins d n) ⊗ₖ N) p m L‖^2 ≤
      ‖interior d n b k q w read p m L‖ * ‖V * Vᵀ‖ := by
  intro V
  let u := (γ 1).arrowCongr (Equiv.refl (Angular.Bits n))
  let v := (γ 0).arrowCongr (Equiv.refl (Angular.Bits n))
  let r := changeIdle u v b k
  let σ := (Equiv.refl P).prodCongr r
  let α := schedule (d.Ports n 1) (d.Ports n 0) b k q
  let β := σ.trans (schedule (e.Ports n 1) (e.Ports n 0) b k q')
  let T (z : P × Still d n b k) := (half (e.layer n) (tip e n) b k q' (σ z)).map Complex.ofReal
  let W := withIdle (Still d n b k) w
  have hT (z : P × Still d n b k) : (T z)ᴴ = (T z)ᵀ := by
    ext i j
    simp only [T,conjTranspose_apply,Matrix.map_apply,Complex.star_def,Complex.conj_ofReal,
      transpose_apply]
  have hpair : ‖paired W⁻¹ T * (paired W⁻¹ T)ᴴ‖ = ‖V*Vᵀ‖ :=
    inactive_norm (e.layer n) (tip e n) _ b k q' w r (tip_eq e n)
  rw [← hpair]
  exact slit (capMatrix d n) (sliceMatrix d n) (capMatrix e n) (sliceMatrix e n)
    (border d e f E n) (ports n γ) (ports n γ) (cap_glue h n) (slice_glue h n)
    α β (change_schedule u v b k q q' he)
    (step d n) (loaded d n read) (step e n) (full d e f E n) M N (full_symm ..) hc
    (from_vertical ..) (from_read read _ hM) (from_read_reverse read _ hM)
    T (fun z => bare_eq e n b k q' (σ z)) hT p m L hL hl W (withIdle_pos _ hw) hN

end Side

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
