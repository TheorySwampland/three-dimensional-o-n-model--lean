module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Finite.Scaled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Matrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read the exact template coefficients in the coordinates of the physical wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Network
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Network.Eliminate.Wall (Test Outer erase row)
open scoped Classical Topology InnerProductSpace

namespace Physical

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {r δ η M K A₀ C b₀ : ℝ} {k : ℕ}

def entry (ν : ProbabilityMeasure Ω) (G : κ → Outer) (X : Test m) (i : κ) :=
  ∫ σ, (G i).val σ * X.val σ ∂ν.toMeasure

def matrix (H : κ → κ → ℝ) (x : κ → ℝ) (i : κ) :=
  ∑ j, H i j * x j

def span (κ : Type) [Fintype κ] := (Fintype.card κ : ℝ) * 2

theorem span_nonneg (κ : Type) [Fintype κ] : 0 ≤ span κ := by
  unfold span
  positivity

theorem entry_le (h : Height.Effective e ν A₀ C b₀ B m F G)
    (X : Test m) (i : κ) :
    |entry ν G X i| ≤ (2*C+1)*prediction X.val m := by
  have he : ⟪e i,row e ν m G X⟫_ℝ = entry ν G X i := by
    rw [Network.Eliminate.Wall.row_apply,inner_sum,sum_eq_single i]
    · rw [real_inner_smul_right (e i) (e i),e.inner_eq_ite,ite_eq_left rfl,mul_one]
      rfl
    · intro k _ hki
      rw [real_inner_smul_right (e i) (e k),e.inner_eq_ite,ite_eq_right (Ne.symm hki),mul_zero]
    simp
  rw [← he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [e.orthonormal.1,one_mul]
  exact h.row_le X

end Physical

namespace Physical

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {r δ η M K A₀ C b₀ : ℝ} {k : ℕ}

theorem matrix_le (h : Height.Effective e ν A₀ C b₀ B m F G)
    {x : κ → ℝ} (hx : ∀ j, |x j| ≤ K) (i : κ) :
    |matrix (Cut.Lattice.gate e ν F G) x i| ≤ span κ * K := by
  have hh := Cut.Lattice.gate_entries e F G h.inverse
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun j _ =>
    show |Cut.Lattice.gate e ν F G i j*x j| ≤ 2*K from ?_) ?_)
  · rw [abs_mul]
    exact mul_le_mul (by simpa only [realNorm_eq] using hh i j)
      (hx j) (abs_nonneg _) zero_le_two
  rw [sum_const,card_univ,nsmul_eq_mul,span,mul_assoc]

theorem matrix_change (h : Height.Effective e ν A₀ C b₀ B m F G)
    {x y : κ → ℝ} (hd : ∀ j, |x j-y j| ≤ K) (i : κ) :
    |matrix (Cut.Lattice.gate e ν F G) x i - matrix (Cut.Lattice.gate e ν F G) y i| ≤
      span κ * K := by
  unfold matrix
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  exact matrix_le h (x := fun j => x j-y j) hd _

end Physical

namespace Physical

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {r δ η M K A₀ C b₀ : ℝ} {k : ℕ}

theorem uniform (h : Height.Effective e ν A₀ C b₀ B m F G)
    (X : Test m) (i : κ) :
    |matrix (Cut.Lattice.gate e ν F G) (entry ν G X) i| ≤
      span κ * ((2*C+1)*prediction X.val m) :=
  matrix_le h (entry_le h X) i

theorem test_price {X : Test m} (hm : 0 < m) (hx : ∀ σ, |X.val σ| ≤ K) :
    prediction X.val m ≤ K := by
  have hb := X.property.1
  refine (prediction_le_integral hm hb.1 (hb.integrable _)).trans
    ((integral_mono (hb.integrable _).abs (integrable_const _) hx).trans_eq ?_)
  rw [integral_const,probReal_univ,one_smul]

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
