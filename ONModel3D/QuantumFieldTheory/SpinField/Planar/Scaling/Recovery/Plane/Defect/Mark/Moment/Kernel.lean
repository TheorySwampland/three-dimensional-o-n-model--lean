module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Channel

/-! A positive panel power can be read around a cycle of two
ordered active words and two gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Matrix Balance.Heat.Board
open Scaling.Equator.Loop.Time.Lower
open scoped Kronecker

abbrev Index (P : Type) := (P × P) × (P × P)

def word {I P : Type} (L k : ℕ) (e : P ≃ (Fin L → I)) (z : Index P) :
    Fin (2 * L + 2 * (2 * k + 1)) → Option (I × I) :=
  Time.loop L (2 * k + 1) (fun t => (e z.1.1 t, e z.2.1 t))
    (fun t => (e z.1.2 t, e z.2.2 t))

variable {I J K P : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype K]

theorem word_interval (A : I × K → Matrix J J ℝ) (hA : ∀ p, (A p).IsHermitian)
    (L k : ℕ) (e : P ≃ (Fin L → I)) (z : Index P) :
    let T := Balance.reflected A
    let C := Time.channel (Time.slab A L)
    C (e z.1.1) (e z.2.1) * T ^ (2 * k + 1) *
        (C (e z.1.2) (e z.2.2))ᵀ * T ^ (2 * k + 1) =
      Time.interval (Time.flag A) (2 * L + 2 * (2 * k + 1)) (word L k e z) := by
  have hSymm (p : I × K) : (A p)ᵀ = A p := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (hA p).eq
  have hPair (x : I × I) : (Time.pair A x).IsHermitian := by
    change (Time.pair A x)ᴴ = Time.pair A x
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [Time.pair, transpose_sum, ← kroneckerMap_transpose, hSymm]
  dsimp only
  rw [word, Time.loop_interval, Time.channel_slab, Time.channel_slab,
    ← Time.interval_reverse (Time.pair A) hPair]
  rfl

private theorem trace_cycle {X : Type} [Fintype X] [DecidableEq X]
    (H T Z : Matrix X X ℝ) (hH : T = Hᵀ * H) (k : ℕ) (a : ℕ+) :
    (((H * T ^ k * Z * T ^ k * Hᵀ) * (H * T ^ k * Z * T ^ k * Hᵀ)ᵀ) ^ a.val).trace =
      ((Z * T ^ (2 * k + 1) * Zᵀ * T ^ (2 * k + 1)) ^ a.val).trace := by
  let E := H * T ^ k
  let G := T ^ (2 * k + 1)
  have hT : Tᵀ = T := by rw [hH, transpose_mul, transpose_transpose]
  have hE : Eᵀ * E = G := by
    calc
      _ = T ^ k * (Hᵀ * H) * T ^ k := by
        simp only [E, transpose_mul, transpose_pow, hT, Matrix.mul_assoc]
      _ = G := by rw [← hH, ← pow_succ, ← pow_add, show k + 1 + k = 2 * k + 1 by omega]
  have hV : H * T ^ k * Z * T ^ k * Hᵀ = E * Z * Eᵀ := by
    simp only [E, transpose_mul, transpose_pow, hT, Matrix.mul_assoc]
  have hVV : (E * Z * Eᵀ) * (E * Z * Eᵀ)ᵀ = E * (Z * G * Zᵀ * Eᵀ) := by
    calc
      _ = E * (Z * (Eᵀ * E) * Zᵀ * Eᵀ) := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [hE]
  rw [hV, hVV, Matrix.trace_mul_pow_comm_of_ne_zero _ _ a.pos.ne', Matrix.mul_assoc, hE]

variable [Fintype P]

theorem panel_cycle (A : I × K → Matrix J J ℝ) (H : Matrix (J × J) (J × J) ℝ)
    (hH : Balance.reflected A = Hᵀ * H) (L k : ℕ) (e : P ≃ (Fin L → I))
    (w : Matrix P P ℝ) (a : ℕ+) :
    let V := Duality.panel A H L k e w
    let T := Balance.reflected A
    let Z := ∑ i, ∑ j, w i j • Time.channel (Time.slab A L) (e i) (e j)
    ((V * Vᵀ) ^ a.val).trace =
      ((Z * T ^ (2 * k + 1) * Zᵀ * T ^ (2 * k + 1)) ^ a.val).trace := by
  exact trace_cycle H (Balance.reflected A) _ hH k a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
