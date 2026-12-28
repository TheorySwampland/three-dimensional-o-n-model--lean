module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Majorant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Control

/-! Freeze one magnetic test when the other magnetic positions are far.
On the complementary region use the two-ball estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

variable {n : ℕ} {f : Fin (n+1) → SpinTest 2} {x : Point 2} {i : Fin (n+1)}
  {l : Fin (n+1) → Fin 2} {y : Config 2 (n+1)} {u v C P Q : ℝ} {j : ℕ} {a : Mode}

open scoped Classical

def sample (G : ScalarStressKernel 2 (Fin 2)) (Δ B q : ℝ) (a : Mode) (j : ℕ)
    (f : Fin (n+1) → SpinTest 2) (x : Point 2) (i : Fin (n+1)) (l : Fin (n+1) → Fin 2)
    (y : Config 2 (n+1)) : ℝ :=
  factor j f x i l y * reading G Δ B q (shellSize j) a x l y

def signalFactor (v : ℝ) (j : ℕ) (f : Fin (n+1) → SpinTest 2) (x : Point 2)
    (i : Fin (n+1)) (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1)) : ℝ :=
  if Alone v x i y then frozen j f x i l y else 0

def signal (G : ScalarStressKernel 2 (Fin 2)) (Δ B q v : ℝ) (a : Mode) (j : ℕ)
    (f : Fin (n+1) → SpinTest 2) (x : Point 2) (i : Fin (n+1)) (l : Fin (n+1) → Fin 2)
    (y : Config 2 (n+1)) : ℝ :=
  signalFactor v j f x i l y * reading G Δ B q (shellSize j) a x l y

def errorMajorant (Δ P C : ℝ) (f : Fin (n+1) → SpinTest 2) (i : Fin (n+1))
    (x : Point 2) (u v : ℝ) (y : Config 2 (n+1)) : ℝ :=
  C^(n+1) * (P / u^3) * magneticMajorant Δ f i x u v y

def signalMajorant (Δ Q C : ℝ) (f : Fin (n+1) → SpinTest 2) (i : Fin (n+1))
    (x : Point 2) (u v : ℝ) (y : Config 2 (n+1)) : ℝ :=
  C^(n+1) * (Q * (u ^ (-(Δ+3)) * (u/v) ^ (4/5:ℝ))) *
    orbitMajorant Δ (supports f) i x u y

theorem errorMajorant_nonneg (hC : 0 < C) (hP : 0 < P) (hu : 0 < u)
    (f : Fin (n+1) → SpinTest 2) (i : Fin (n+1)) (x : Point 2) (v : ℝ)
    (y : Config 2 (n+1)) : 0 ≤ errorMajorant Δ P C f i x u v y :=
  mul_nonneg (by positivity) (magneticMajorant_nonneg Δ f i x hu v y)

theorem signalMajorant_nonneg (hC : 0 < C) (hQ : 0 < Q) (hu : 0 < u) (hv : 0 < v)
    (f : Fin (n+1) → SpinTest 2) (i : Fin (n+1)) (x : Point 2)
    (y : Config 2 (n+1)) : 0 ≤ signalMajorant Δ Q C f i x u v y :=
  mul_nonneg (by positivity) (orbitMajorant_nonneg _ _ _ _ _ _)

theorem Control.error (hr : Control G Δ B n a P Q q) (hP : 0 < P)
    (hf : TestBound f C) (i : Fin (n+1)) (j : ℕ) (x : Point 2) (v : ℝ)
    (l : Fin (n+1) → Fin 2) (hy : Function.Injective y) :
    |sample G Δ B q a j f x i l y - signal G Δ B q v a j f x i l y| ≤
      errorMajorant Δ P C f i x (shellSize j) v y := by
  have hC := hf.pos
  have hu := shellSize_pos j
  rw [sample, signal, ← sub_mul, abs_mul]
  by_cases h : fixedFactor j f x i l y = 0
  · simp only [factor, signalFactor, frozen, h, zero_mul, ite_self, sub_zero, abs_zero]
    exact errorMajorant_nonneg hC hP hu _ _ _ _ _
  have hs := supported_of_fixedFactor h
  have he := hr.point hu (shellSize_le_one j) x i l y hy hs.1
  unfold signalFactor errorMajorant
  split_ifs with hd
  · refine (mul_le_mul (hf.error _ _ hs.1) he (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (hs.bound_error Δ v) (by positivity)
  · rw [sub_zero]
    refine (mul_le_mul (hf.full _ _ _ _ _) he (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs.bound_close hu hd Δ) (by positivity)

theorem signalFactor_move (v : ℝ) (j : ℕ) (f : Fin (n+1) → SpinTest 2)
    (x : Point 2) (i : Fin (n+1)) (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1))
    (k : Fin 3) :
    signalFactor v j f x i l (move x k i y) = signalFactor v j f x i l y := by
  have he : Alone v x i (move x k i y) ↔ Alone v x i y := by
    simp only [Alone, radius_move]
  by_cases hd : Alone v x i y
  · rw [signalFactor, signalFactor, ite_eq_left (he.mpr hd), ite_eq_left hd, frozen_move]
  rw [signalFactor, signalFactor, ite_eq_right (mt he.mp hd), ite_eq_right hd]

theorem Control.signal (hr : Control G Δ B n a P Q q) (hQ : 0 < Q) (hf : TestBound f C)
    (hv : 8*shellSize j ≤ v) (l : Fin (n+1) → Fin 2) (hy : Clear x a.1 i y) :
    |movedSum x a.1 i (Contact.signal G Δ B q v a j f x i l) y| ≤
      signalMajorant Δ Q C f i x (shellSize j) v y := by
  have hC := hf.pos
  have hu := shellSize_pos j
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hn := signalMajorant_nonneg (Δ := Δ) hC hQ hu hv' f i x y
  simp only [movedSum, Contact.signal, signalFactor_move, ← mul_add]
  rw [abs_mul, signalFactor]
  split_ifs with hd
  · by_cases h : fixedFactor j f x i l y = 0
    · rw [frozen, h, zero_mul, abs_zero, zero_mul]
      exact hn
    have hs := supported_of_fixedFactor h
    have he := hr.average hu hv x i l y hy hs.1 hd
    rw [signalMajorant, hs.majorant, mul_assoc (C^(n+1))]
    exact mul_le_mul (hf.frozen _ _ _ _ _) he (abs_nonneg _) (by positivity)
  · rw [abs_zero, zero_mul]
    exact hn

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
