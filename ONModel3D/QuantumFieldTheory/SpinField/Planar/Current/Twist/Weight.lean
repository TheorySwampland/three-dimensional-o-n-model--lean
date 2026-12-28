module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Chain

/-! Factorization of the unshifted free law and of the endpoint fields.
Every layer is counted twice with half its potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Column

open StatisticalMechanics NonGaussian
open FixedCenter.Large.Charge (halfWeight plane)
open FixedCenter.Large.Cylinder (vertical)
open Susceptibility.Ray (axes)
open LeeYang (projection)
open scoped InnerProductSpace

variable {B Ω : Finset Site} {t : ℤ} {n : ℕ}
  (hb : ∀ x ∈ B, x 0 = 0) (hΩ : Ω = Prism.column 0 B t n)

theorem potential_exp (s : Pattern 2 B) : Real.exp (potential B s) = weight betaChi B 0 s := by
  simpa only [potential, ContinuousMap.coe_mk, projection, Pi.zero_apply, zero_mul, Finset.sum_const_zero, Real.exp_zero, mul_one]
    using weight_action 0 s

include hb in
theorem free_product (t : ℤ) (n : ℕ) (σ : SpinConfiguration 2) :
    let s := fun j : ℕ => Prism.rowAt 0 B (t + j) σ
    Prism.freeWeight betaChi (Prism.column 0 B t n) σ =
      (∏ j : Fin (n+1), weight betaChi B 0 (s j)) *
        ∏ j : Fin n, Prism.kernel 2 B betaChi (s j) (s (j.val + 1)) := by
  intro s
  induction n with
  | zero =>
    simp [Prism.column_zero, Prism.freeWeight_level, s]
  | succ n ih =>
    have he := Prism.freeWeight_split betaChi hb t n 0 σ
    rw [Nat.add_zero, Prism.column_zero, Prism.freeWeight_level] at he
    rw [he, ih, Fin.prod_univ_castSucc (fun j : Fin (n+1+1) => weight betaChi B 0 (s j)),
      Fin.prod_univ_castSucc
      (fun j : Fin (n+1) => Prism.kernel 2 B betaChi (s j) (s (j.val + 1)))]
    have ht : t + n + 1 = t + ((n + 1 : ℕ) : ℤ) := by omega
    rw [ht]
    change (_ * _ * Prism.kernel 2 B betaChi (s n) (s (n+1))) *
      weight betaChi B 0 (s (n+1)) = _
    simp only [Fin.val_last, Fin.val_castSucc]
    ac_rfl

theorem free_rows (η : Pattern 2 Ω) :
    let s := rows hb hΩ η
    weight betaChi Ω 0 η =
      (∏ j : Fin (n+1), weight betaChi B 0 (s j)) *
        ∏ j : Fin n, Prism.kernel 2 B betaChi (s j.castSucc) (s j.succ) := by
  intro s
  let σ := fillRegion Ω PhaseDiagram.XY.aligned η
  have hp (j : Fin (n+1)) : Prism.rowAt 0 B (t + j) σ = s j := by
    funext x
    change fillRegion Ω PhaseDiagram.XY.aligned η (place t j x.val) = _
    rw [fillRegion, dite_eq_left (place_mem hΩ j x)]
    rfl
  have he : weight betaChi Ω 0 η = Prism.freeWeight betaChi (Prism.column 0 B t n) σ := by
    rw [← hΩ]
    exact (Prism.freeWeight_fill _ _ _ _).symm
  rw [he, free_product hb]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_)
    (Finset.prod_congr rfl fun j _ => ?_)
  · exact congrArg (weight betaChi B 0) (hp j)
  · exact congrArg₂ (fun x y => Prism.kernel 2 B betaChi x y) (hp j.castSucc) (hp j.succ)

def source (B : Finset Site) (i : Fin (2 : ℕ+)) : C(Pattern 2 B, ℂ) :=
  ⟨fun s => (Real.exp (potential B s / 2 + projection (fun _ => betaChi) i s) : ℂ),
    Complex.continuous_ofReal.comp (((potential B).continuous.div_const 2).add
      (LeeYang.continuous_projection _ _)).rexp⟩

def jump (B : Finset Site) (μ : ℝ) (x y : Pattern 2 B) : ℂ :=
  Complex.exp (betaChi * vertical 0 1 μ x y)

theorem link_eq (μ : ℝ) (x y : Pattern 2 B) :
    link B μ (x,y) =
      halfWeight (potential B) x * jump B μ x y * halfWeight (potential B) y := by
  rw [jump, vertical_eq]
  rfl

theorem path_weight (a : ℕ → ℝ) (s : Fin (n+1) → Pattern 2 B) :
    halfWeight (potential B) (s 0) * path B a n 0 s * halfWeight (potential B) (s (Fin.last n)) =
      (∏ j, (weight betaChi B 0 (s j) : ℂ)) *
        ∏ j : Fin n, jump B (a j) (s j.castSucc) (s j.succ) := by
  let h (j : Fin (n+1)) := halfWeight (potential B) (s j)
  have hh (j : Fin (n+1)) : (weight betaChi B 0 (s j) : ℂ) = h j * h j := by
    rw [← potential_exp]
    change _ = (Real.exp (potential B (s j) / 2) : ℂ) * (Real.exp (potential B (s j) / 2) : ℂ)
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
  simp only [path, link_eq, zero_add, hh, Finset.prod_mul_distrib]
  conv_rhs =>
    lhs
    lhs
    rw [Fin.prod_univ_succ]
  conv_rhs =>
    lhs
    rhs
    rw [Fin.prod_univ_castSucc]
  unfold h
  ac_rfl

theorem source_eq (i : Fin (2 : ℕ+)) (s : Pattern 2 B) :
    source B i s =
      halfWeight (potential B) s * (Real.exp (projection (fun _ => betaChi) i s) : ℂ) := by
  simp [source, halfWeight, Real.exp_add]

theorem jump_zero (x y : Pattern 2 B) : jump B 0 x y = (Prism.kernel 2 B betaChi x y : ℂ) := by
  rw [jump, vertical, Prism.kernel_apply]
  simp [FixedCenter.Large.Cylinder.edge_zero]

theorem free_path (η : Pattern 2 Ω) :
    let s := rows hb hΩ η
    halfWeight (potential B) (s 0) * path B 0 n 0 s * halfWeight (potential B) (s (Fin.last n)) =
      (weight betaChi Ω 0 η : ℂ) := by
  intro s
  rw [path_weight, free_rows hb hΩ]
  simp only [Pi.zero_apply, jump_zero, Complex.ofReal_mul, Complex.ofReal_prod]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Column
end
