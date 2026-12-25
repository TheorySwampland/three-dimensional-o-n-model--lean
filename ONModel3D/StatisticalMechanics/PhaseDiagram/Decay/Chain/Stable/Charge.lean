module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Mean

/-! The mean of a word is real, and it vanishes when the charges do not add up to zero, item 9 of
decay-vanish.md, section four. A double label has charge two, an ordinary one has charge one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open QuantumFieldTheory.SpinField.Critical.AngularCharge (coord_rotation)
open Graph.Source (flip coord_flip)
open scoped ComplexConjugate

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {R : ℕ}
  {A : List Atom} {W : List Piece}

/-- The charge of a label. -/
def Atom.charge : Atom → ℤ
  | .pole s _ => if s then 2 else -2
  | .wave s _ => if s then 1 else -1

/-- The charge of a word. -/
def total (A : List Atom) : ℤ := (A.map Atom.charge).sum

theorem value_cons (a : Atom) (A : List Atom) (σ : SpinConfiguration N) :
    value i j ν R (a :: A) σ = a.value i j ν R σ * value i j ν R A σ := by
  simp [value]

theorem atom_rotate {u : ℂ} (hu : u * conj u = 1) {σ τ : SpinConfiguration N}
    (h : ∀ x, coord i j (τ x) = u * coord i j (σ x)) (a : Atom) :
    a.value i j ν R τ = u ^ a.charge * a.value i j ν R σ := by
  have h1 : conj u = u⁻¹ := (inv_eq_of_mul_eq_one_right hu).symm
  have h2 (w : Site →₀ ℝ) : (w.sum fun x a => (a : ℂ) * coord i j (τ x)) =
      u * w.sum fun x a => (a : ℂ) * coord i j (σ x) := by
    simp only [h,Finsupp.sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  cases a with
  | pole s x =>
    cases s
    · simp only [Atom.value,Atom.charge,signed,h,Bool.false_eq_true,ite_false,map_pow,map_mul,h1]
      rw [zpow_neg,← inv_zpow,show (2:ℤ) = ((2:ℕ):ℤ) from rfl,zpow_natCast]
      ring
    · simp only [Atom.value,Atom.charge,signed,h,ite_true]
      rw [show (2:ℤ) = ((2:ℕ):ℤ) from rfl,zpow_natCast]
      ring
  | wave s w =>
    cases s
    · simp only [Atom.value,Atom.charge,signed,h2,Bool.false_eq_true,ite_false,map_mul,h1]
      rw [zpow_neg_one,mul_div_assoc]
    · simp only [Atom.value,Atom.charge,signed,h2,ite_true]
      rw [zpow_one,mul_div_assoc]

theorem value_rotate {u : ℂ} (hu : u * conj u = 1) {σ τ : SpinConfiguration N}
    (h : ∀ x, coord i j (τ x) = u * coord i j (σ x)) (A : List Atom) :
    value i j ν R A τ = u ^ total A * value i j ν R A σ := by
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hu
  induction A with
  | nil => simp [value,total]
  | cons a A ih =>
    have h1 : total (a :: A) = a.charge + total A := by simp [total]
    rw [value_cons,value_cons,ih,atom_rotate hu h,h1,zpow_add₀ hu0]
    ring

/-- A word with a charge has mean zero. -/
theorem mean_neutral (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hA : total A ≠ 0) :
    mean i j ν R A = 0 := by
  have hd : (total A : ℂ) ≠ 0 := by exact_mod_cast hA
  let s : ℝ := -(Real.pi / total A)
  let u : ℂ := Complex.exp (↑(-s) * Complex.I)
  have hu : u * conj u = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h1 : u ^ total A = -1 := by
    rw [← Complex.exp_intCast_mul,← Complex.exp_pi_mul_I]
    congr 1
    simp only [s,neg_neg]
    push_cast
    field_simp
  have hr := Growth.integral_preserving
    ((Growth.reflected h).2.1 (Critical.planeRotation hij s)) (continuous_value i j ν R A)
  have h2 (σ : SpinConfiguration N) :
      value i j ν R A (Critical.rotate (Critical.planeRotation hij s) σ) = -value i j ν R A σ := by
    rw [value_rotate (τ := Critical.rotate (Critical.planeRotation hij s) σ) hu
      (fun x => coord_rotation hij s (σ x)) A,h1,neg_one_mul]
  simp only [h2,integral_neg] at hr
  have h3 : (∫ σ, value i j ν R A σ ∂ν.toMeasure) = 0 := by linear_combination -hr / 2
  rw [mean,h3,Complex.zero_re]

theorem atom_flip {σ τ : SpinConfiguration N} (h : ∀ x, coord i j (τ x) = conj (coord i j (σ x)))
    (a : Atom) : a.value i j ν R τ = conj (a.value i j ν R σ) := by
  cases a with
  | pole s x => cases s <;> simp [Atom.value,signed,h]
  | wave s w =>
    have h2 (w : Site →₀ ℝ) : (w.sum fun x a => (a : ℂ) * coord i j (τ x)) =
        conj (w.sum fun x a => (a : ℂ) * coord i j (σ x)) := by
      simp only [h,Finsupp.sum,map_sum,map_mul,Complex.conj_ofReal]
    cases s <;> simp only [Atom.value,signed,h2] <;> simp

/-- The complex mean of a word is real. -/
theorem integral_value (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (A : List Atom) :
    (∫ σ, value i j ν R A σ ∂ν.toMeasure) = (mean i j ν R A : ℂ) := by
  have hr := Growth.integral_preserving ((Growth.reflected h).2.1 (flip j))
    (continuous_value i j ν R A)
  have h2 (A : List Atom) (σ : SpinConfiguration N) :
      value i j ν R A (Critical.rotate (flip j) σ) = conj (value i j ν R A σ) := by
    induction A with
    | nil => simp [value]
    | cons a A ih =>
      rw [value_cons,value_cons,ih,map_mul,atom_flip (τ := Critical.rotate (flip j) σ)
        fun x => coord_flip hij (σ x)]
  simp only [h2,integral_conj] at hr
  exact (Complex.conj_eq_iff_re.mp hr).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
