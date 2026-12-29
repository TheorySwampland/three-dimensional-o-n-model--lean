module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Panel
import Mathlib.Tactic.Ring

/-! The squared norm of the weighted half panel is a weighted trace
of the full two-gap open density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch

open Matrix Balance.Heat.Board
open Scaling.Equator.Loop.Time.Lower
open scoped Classical Kronecker

section Weighted

variable {I J K O P : Type} [Fintype J] [Fintype K] [Fintype O] [Fintype P]

private def weighted (V : Matrix (I × K) (J × J) ℝ) (e : P ≃ I) (w : Matrix P P ℝ) :
    Matrix (J × J) (J × J) ℝ :=
  ∑ i, ∑ j, w i j • Time.channel V (e i) (e j)

private theorem trace_weighted (V : Matrix (I × K) (J × J) ℝ) (U : O → Matrix J J ℝ)
    (e : P ≃ I) (w : Matrix P P ℝ) :
    (weighted V e w * Balance.reflected U * (weighted V e w)ᵀ * (Balance.reflected U)ᵀ).trace =
      (((Time.density V U).submatrix (e.prodCongr e) (e.prodCongr e)) * (w ⊗ₖ w)).trace := by
  let C (i j : P) := Time.channel V (e i) (e j)
  let T := Balance.reflected U
  let D := (Time.density V U).submatrix (e.prodCongr e) (e.prodCongr e)
  have hD : Dᵀ = D := by
    dsimp only [D,Time.density]
    rw [transpose_submatrix,transpose_mul,transpose_transpose]
  have hentry (i j k l : P) : D (i,j) (k,l) = (C i k*T*(C j l)ᵀ*Tᵀ).trace :=
    Time.density_entry V U (e i) (e j) (e k) (e l)
  have hsum (i j : P) : (D*(w ⊗ₖ w)ᵀ) (i,j) (i,j) =
      ∑ k, ∑ l, w i k*w j l * (C i k*T*(C j l)ᵀ*Tᵀ).trace := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [transpose_apply,kroneckerMap_apply,hentry]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  change _ = (D*(w ⊗ₖ w)).trace
  calc
    _ = ∑ i, ∑ k, ∑ j, ∑ l, w i k*w j l * (C i k*T*(C j l)ᵀ*Tᵀ).trace := by
      let Z := ∑ i, ∑ k, w i k • C i k
      let W := T * (Zᵀ * Tᵀ)
      calc
        _ = (Z*W).trace := by
          change (Z*T*Zᵀ*Tᵀ).trace = _
          simp only [W,Matrix.mul_assoc]
        _ = ∑ i, ∑ k, w i k * (C i k*W).trace := by
          simp only [Z,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul]
        _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          simp only [W,Z,transpose_sum,transpose_smul,Matrix.sum_mul,
            Matrix.mul_smul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,Finset.mul_sum,
            mul_assoc]
    _ = ∑ i, ∑ j, ∑ k, ∑ l, w i k*w j l * (C i k*T*(C j l)ᵀ*Tᵀ).trace :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = (D*(w ⊗ₖ w)ᵀ).trace := by
      change _ = ∑ z : P × P, (D*(w ⊗ₖ w)ᵀ) z z
      rw [Fintype.sum_prod_type]
      simp only [hsum]
    _ = _ := by
      rw [← trace_transpose (D*(w ⊗ₖ w)ᵀ),transpose_mul,transpose_transpose,hD,trace_mul_comm]

end Weighted

section Panel

variable {I J K P : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype K] [Fintype P]

theorem panel_trace_of_gram (A : I × K → Matrix J J ℝ) (H : Matrix (J × J) (J × J) ℝ)
    (L k : ℕ) (e : P ≃ (Fin L → I)) (w : Matrix P P ℝ) (hH : Balance.reflected A = Hᵀ*H) :
    let V := Duality.panel A H L k e w
    (V*Vᵀ).trace =
      (((Time.active A L (2*k+1)).submatrix (e.prodCongr e) (e.prodCongr e)) * (w ⊗ₖ w)).trace := by
  let T := Balance.reflected A
  let Z := weighted (Time.slab A L) e w
  have hT : Tᵀ = T := by
    change (Balance.reflected A)ᵀ = Balance.reflected A
    rw [hH,transpose_mul,transpose_transpose]
  have hTk (p : ℕ) : (T^p)ᵀ = T^p := by rw [transpose_pow,hT]
  have he : T^k*T*T^k = T^(2*k+1) := by
    rw [← pow_succ,← pow_add,show k+1+k = 2*k+1 by omega]
  dsimp only
  unfold Duality.panel
  change ((H * T^k * Z * T^k * Hᵀ) * (H * T^k * Z * T^k * Hᵀ)ᵀ).trace = _
  calc
    _ = (H * (T^k * Z * T^k) * Hᵀ * (H * (T^k * Z * T^k) * Hᵀ)ᵀ).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((T^k*Z*T^k)*T*(T^k*Z*T^k)ᵀ*T).trace := by
      let M := T^k*Z*T^k
      change ((H*M*Hᵀ)*(H*M*Hᵀ)ᵀ).trace = (M*T*Mᵀ*T).trace
      rw [transpose_mul,transpose_mul,transpose_transpose]
      calc
        _ = (H*(M*Hᵀ*H*Mᵀ*Hᵀ)).trace := by simp only [Matrix.mul_assoc]
        _ = (M*(Hᵀ*H)*Mᵀ*(Hᵀ*H)).trace := by
          rw [trace_mul_comm H]
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [← hH]
    _ = (Z*T^(2*k+1)*Zᵀ*(T^(2*k+1))ᵀ).trace := by
      rw [transpose_mul,transpose_mul,hTk,hTk]
      calc
        _ = (T^k*(Z*(T^k*T*T^k)*Zᵀ*T^k*T)).trace := by simp only [Matrix.mul_assoc]
        _ = (Z*(T^k*T*T^k)*Zᵀ*(T^k*T*T^k)).trace := by
          rw [trace_mul_comm]
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [he]
    _ = _ := by
      have h := trace_weighted (Time.slab A L) (Time.interval A (2*k+1)) e w
      rw [Time.reflected_interval] at h
      exact h

end Panel
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch
end
