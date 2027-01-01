module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Physical.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Observe the real linear operation in a fixed physical frame. The gate coordinates are those of the unaltered lattice erasure. -/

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

def input (h : R.Housed P z m) (f : I → ℝ) : Test m :=
  ⟨R.shifted P z f,R.shifted_bounded P z f,h f⟩

structure Aligned (ν : ProbabilityMeasure Ω)
    (Q : Model (↥S → A)) (T : Kernel (↥S → A) J) (R : Kernel (↥S → A) I)
    (P : Sensor A 0 L) (z : Site) (B m : ℕ) (M η : ℝ)
    (F : κ → Test m) (G : κ → Outer)
    (inside : κ → J → ℝ) (outside : κ → (I → ℝ) → ℝ) : Prop where
  valid : 0 < m
  scale : 1 ≤ B
  source : R.Housed P z m
  paid : Residual Q T R P z m η
  cap : ∀ i y, |inside i y| ≤ M
  column : ∀ i, ∀ n ≥ m, prediction ((F i).val - T.shifted P z (inside i)) n ≤ η
  row : ∀ (f : I → ℝ), ∀ K ≥ (0:ℝ), (∀ i, |f i| ≤ K) →
    ∀ j, |entry ν G (input source f) j-outside j f| ≤ η*K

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

theorem shifted_remove (P : Sensor A 0 L) (T : Kernel (↥S → A) J) (z : Site)
    (X : J → ℝ) (Y : κ → J → ℝ) (a : κ → ℝ) :
    T.shifted P z (fun y => X y - ∑ i, a i * Y i y) =
      remove (T.shifted P z X) (fun i => T.shifted P z (Y i)) a := by
  funext σ
  simp only [remove,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Kernel.shifted,Kernel.value,Function.comp_apply,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => mul_left_comm ..

theorem physical_price {X Y : Observable}
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y)
    (he : prediction (X-Y) m ≤ K) :
    prediction Y m ≤ prediction X m + K := by
  have hp := prediction_add_le hx ((hx.sub hy).smul (-1)) m
  rw [prediction_smul,abs_neg,abs_one,one_mul,neg_one_smul,← sub_eq_add_neg,
    sub_sub_cancel] at hp
  exact hp.trans (add_le_add le_rfl he)

def surcharge (κ : Type) [Fintype κ] (C M : ℝ) :=
  1 + Fintype.card κ * (span κ * (2*C+1) + span κ * M)

theorem ordinary_price (hm : 0 < m) (f : J → ℝ) (hf : ∀ j, |f j| ≤ K) :
    prediction (T.shifted P z f) m ≤ K := by
  have hx := T.shifted_bounded P z f
  refine (prediction_le_integral hm hx.1 (hx.integrable _)).trans
    ((integral_mono (hx.integrable _).abs (integrable_const _) (fun _ => T.value_le P hf _)).trans_eq ?_)
  rw [integral_const,probReal_univ,one_smul]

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

variable {inside : κ → J → ℝ} {outside : κ → (I → ℝ) → ℝ}
    (h : Aligned ν Q T R P z B m M η F G inside outside)
    (he : Height.Effective e ν A₀ C b₀ B m F G)
local notation "H" => Cut.Lattice.gate e ν F G
local notation "W" => Scalar.sweep Q T R H inside outside
local notation "V" => T.reference P z m (B*m)
local notation "U" => R.reference P z n m

include h he in
theorem observed (hC : 0 ≤ C) (f : I → ℝ) (hK : 0 ≤ K) (hf : ∀ i, |f i| ≤ K)
    (hn : m ≤ n) :
    prediction (T.shifted P z ((W) f)) n ≤
      prediction (erase e ν F G (input h.source f)).val n + surcharge κ C M * η*K := by
  have hn' := h.valid.trans_le hn
  let X := input h.source f
  have hj : prediction X.val m ≤ K := ordinary_price h.valid f hf
  refine physical_price (erase e ν F G X).property.1 (T.shifted_bounded P z _) ?_
  rw [remove_eq]
  change prediction (remove X.val _ _ - T.shifted P z (fun y =>
    Q.average T R f y - ∑ i, matrix H (fun j => outside j f) i * inside i y)) n ≤ _
  rw [shifted_remove]
  have hh (i) : |matrix H (entry ν G X) i| ≤ span κ * ((2*C+1)*K) :=
    (uniform he X i).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hj (by positivity)) (span_nonneg _))
  refine (remove_price X.property.1 (T.shifted_bounded P z _)
    (fun i => (F i).property.1) (fun i => T.shifted_bounded P z (inside i))
    (h.paid.transfer h.valid hn f hK hf) (fun i => h.column i n hn)
    (fun i => ordinary_price hn' _ (h.cap i)) hh
    (fun i => matrix_change he (h.row f K hK hf) i)).trans_eq ?_
  unfold surcharge
  ring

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

variable {inside : κ → J → ℝ} {outside : κ → (I → ℝ) → ℝ}
    (h : Aligned ν Q T R P z B m M η F G inside outside)
    (he : Height.Effective e ν A₀ C b₀ B m F G)
local notation "H" => Cut.Lattice.gate e ν F G
local notation "W" => Scalar.sweep Q T R H inside outside
local notation "V" => T.reference P z m (B*m)
local notation "U" => R.reference P z n m

include h he in
theorem inner_step (hC : 0 ≤ C) (f : I → ℝ) (hK : 0 ≤ K) (hf : ∀ i, |f i| ≤ K) (n : ℕ) :
    (V).inner ((W) f) ≤ (1+(2*(2*C+1))*A₀)*(R.reference P z n m).outer f + surcharge κ C M * η*K :=
  (observed h he hC f hK hf le_rfl).trans (add_le_add (he.last (input h.source f)) le_rfl)

include h he in
theorem outer_step (hC : 0 ≤ C) (f : I → ℝ) (hK : 0 ≤ K) (hf : ∀ i, |f i| ≤ K) (n : ℕ) :
    (V).outer ((W) f) ≤ (B:ℝ)^(-b₀)*(R.reference P z n m).outer f + surcharge κ C M * η*K :=
  (observed h he hC f hK hf (Nat.le_mul_of_pos_left m h.scale)).trans
    (add_le_add (he.step (input h.source f)) le_rfl)

include h he in
theorem local_step (f : I → ℝ) (hK : 0 ≤ K) (hf : ∀ i, |f i| ≤ K)
    (n : ℕ) :
    (V).absMean ((W) f) ≤ (V).absMean (Q.average T R f) +
      Fintype.card κ * ((span κ * ((2*C+1)*(R.reference P z n m).outer f) + span κ * (η*K))*M) := by
  let x (j) := outside j f
  let X := input h.source f
  have hm (i) : |matrix H x i| ≤ span κ * ((2*C+1)*(R.reference P z n m).outer f) + span κ * (η*K) := by
    refine (abs_le.mpr ?_)
    have hi := abs_le.mp (uniform he X i)
    have ho := abs_le.mp (matrix_change he (x := entry ν G X) (y := x) (h.row f K hK hf) i)
    have hq : (R.reference P z n m).outer f = prediction X.val m := rfl
    rw [hq]
    constructor <;> linarith only [hi.1,hi.2,ho.1,ho.2]
  apply sub_le_iff_le_add'.mp
  unfold Scalar.Charge.absMean Scalar.Charge.mean
  rw [← sum_sub_distrib]
  let Z := Fintype.card κ * ((span κ * ((2*C+1)*(R.reference P z n m).outer f) + span κ * (η*K))*M)
  refine le_trans (b := ∑ j, (V).μ j * Z) (sum_le_sum fun j _ => ?_) ?_
  · rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ ((V).positive j)
    change |Q.average T R f j - ∑ i, matrix H x i * inside i j| - |Q.average T R f j| ≤ Z
    apply sub_le_iff_le_add'.mpr
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
      (abs_mul ..).trans_le (mul_le_mul (hm i) (h.cap i j) (abs_nonneg _)
        ((abs_nonneg _).trans (hm i)))).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]))
  rw [← sum_mul,Scalar.Charge.total,one_mul]

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
