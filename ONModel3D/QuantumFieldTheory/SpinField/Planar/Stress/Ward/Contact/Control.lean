module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Envelope

/-! Two estimates for a shell at radius u. Both are uniform in the
half-separation below a fixed small multiple of u. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Wick Insertion.Small

variable {n : ℕ} {x : Point 2} {y : Config 2 (n+1)} {u v : ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}

def reading (G : ScalarStressKernel 2 (Fin 2)) (Δ B q u : ℝ) (a : Mode)
    (x : Point 2) (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1)) : ℝ :=
  splitStress G Δ B (4*u*q) (mode a) x (.inl ∘ l) y

structure Control (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (n : ℕ) (a : Mode)
    (P Q q : ℝ) : Prop where
  point : ∀ {u : ℝ}, 0 < u → u ≤ 1 → ∀ (x : Point 2) (i : Fin (n+1))
    (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1)), Function.Injective y → Active u x i y →
    |reading G Δ B q u a x l y| ≤ P / u^3 * envelope Δ i y
  average : ∀ {u v : ℝ}, 0 < u → 8*u ≤ v → ∀ (x : Point 2) (i : Fin (n+1))
    (l : Fin (n+1) → Fin 2) (y : Config 2 (n+1)),
    Clear x a.1 i y → Active u x i y → Alone v x i y →
    |movedSum x a.1 i (reading G Δ B q u a x l) y| ≤
      Q * (u ^ (-(Δ+3)) * (u/v) ^ (4/5:ℝ)) * orderedWeight Δ x (y ∘ i.succAbove)

theorem reading_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K₀ m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hq : 0 < q) (hq' : q < 1/16)
    (hu : 0 < u) (hu' : u ≤ 1) (i : Fin (n+1))
    (l : Fin (n+1) → Fin 2) (hy : Function.Injective y) (ha : Active u x i y)
    (a : Mode) {C : ℝ} (hm : Real.sqrt |profile G Δ B (mode a) (mode a) ((16*q)^2)| ≤ C) :
    |reading G Δ B q u a x l y| ≤
      (64 * C * magneticCount Δ (n+1)) / u^3 * envelope Δ i y := by
  obtain ⟨b,hb⟩ := exists_nearest x y i.pos
  have hv := order_last i b
  have ht := order_penultimate i b
  have hr : 1 ≤ 4 / u := by rw [le_div_iff₀ hu]; linarith
  have hr' : 4 / u * (4*u*q) = 16*q := by field_simp; ring
  have hd (j) : 2 ≤ 4 / u * radius (y j - x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hu]
    linarith [ha.1 j]
  have he := split_magnetic_profile hν hS h hG hc hr
    (by positivity : 0 < 4*u*q) (by rw [hr']; linarith) l hb (terminal_swap hv ht).1 hy hd
    (mode a) B
  rw [hr', ← weight_swap hv ht] at he
  have hC := (Real.sqrt_nonneg _).trans hm
  have hM := magneticCount_pos Δ (n+1)
  refine he.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hm (by positivity))
    (mul_le_mul_of_nonneg_left (weight_le_envelope Δ i b y) hM.le)
    (mul_nonneg hM.le (magneticWeight_nonneg _ _ _)) (by positivity)).trans_eq ?_)
  ring

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
