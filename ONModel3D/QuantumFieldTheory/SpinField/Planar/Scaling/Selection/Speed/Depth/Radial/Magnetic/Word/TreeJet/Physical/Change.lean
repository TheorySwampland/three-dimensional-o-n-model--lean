module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Physical.Row
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replace the original inner columns and scalar coefficients in the physical erasure. -/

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

def remove (X : Observable) (F : κ → Observable) (x : κ → ℝ) : Observable :=
  X - ∑ i, x i • F i

theorem remove_eq (e : OrthonormalBasis κ ℝ (low Λ Δ d)) (ν : ProbabilityMeasure Ω)
    (F : κ → Test m) (G : κ → Outer) (X : Test m) :
    (erase e ν F G X).val =
      remove X.val (fun i => (F i).val) (matrix (Cut.Lattice.gate e ν F G) (entry ν G X)) := by
  funext σ
  rw [Cut.Lattice.erase_formula,remove,Pi.sub_apply,Finset.sum_apply]
  refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
  rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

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

theorem remove_price {X Y : Observable} {f g : κ → Observable} {x y : κ → ℝ}
    {a b c D : ℝ}
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y)
    (hf : ∀ i, IsBoundedObservable (f i)) (hg : ∀ i, IsBoundedObservable (g i))
    (hX : prediction (X-Y) n ≤ K) (hF : ∀ i, prediction (f i-g i) n ≤ a)
    (hG : ∀ i, prediction (g i) n ≤ b)
    (h₀ : ∀ i, |x i| ≤ c) (h₁ : ∀ i, |x i-y i| ≤ D) :
    prediction (remove X f x - remove Y g y) n ≤
      K + Fintype.card κ * (c*a+D*b) := by
  let E i := x i • (f i-g i) + (x i-y i) • g i
  have hb (i) : IsBoundedObservable (E i) :=
    (((hf i).sub (hg i)).smul _).add ((hg i).smul _)
  have he (i) : prediction (E i) n ≤ c*a+D*b := by
    refine (prediction_add_le (((hf i).sub (hg i)).smul (x i))
      ((hg i).smul (x i-y i)) n).trans ?_
    rw [prediction_smul,prediction_smul]
    exact add_le_add (mul_le_mul (h₀ i) (hF i) (prediction_nonneg ..)
      ((abs_nonneg _).trans (h₀ i))) (mul_le_mul (h₁ i) (hG i)
      (prediction_nonneg ..) ((abs_nonneg _).trans (h₁ i)))
  have hi : (∑ i, x i • f i) - ∑ i, y i • g i = ∑ i, E i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [E,smul_sub,sub_smul,sub_add_sub_cancel]
  rw [remove,remove,sub_sub_sub_comm,hi,sub_eq_add_neg (X-Y),← neg_one_smul ℝ]
  refine (prediction_add_le (hx.sub hy)
    ((IsBoundedObservable.finsetSum E hb univ).smul (-1)) n).trans ?_
  rw [prediction_smul,abs_neg,abs_one,one_mul]
  exact add_le_add hX ((prediction_finsetSum_le n E hb univ).trans
    ((sum_le_sum fun i _ => he i).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])))

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
