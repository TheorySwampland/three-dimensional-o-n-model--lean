module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Vector

/-! Polarization of the tensor labels. Opposite directions give diagonal
differences and the off-diagonal entries through the real axis. A normalized sum of
two transverse basis vectors gives their symmetric cross term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Matrix (vecMulVec)

abbrev MatrixSpace (N : ℕ+) := Matrix (Fin N) (Fin N) ℂ

def square (v : Fin N → ℂ) : MatrixSpace N := vecMulVec v v

def cross (u v : Fin N → ℂ) : MatrixSpace N := vecMulVec u v + vecMulVec v u

variable {P : MatrixSpace N → Prop} {f : Fin N → ℝ} {a b : Fin N}

theorem square_null (hi : f i = 0) :
    square (Circle.null i f) = square (basis i) - square (realVector f) +
      Complex.I • cross (basis i) (realVector f) := by
  rw [null_eq i hi,square,square,square,cross,Matrix.add_vecMulVec,Matrix.vecMulVec_add,
    Matrix.vecMulVec_add,Matrix.vecMulVec_smul,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,
    Matrix.smul_vecMulVec,smul_smul,Complex.I_mul_I,neg_one_smul,smul_add]
  abel

theorem square_neg (hi : f i = 0) :
    square (Circle.null i (-f)) = square (basis i) - square (realVector f) -
      Complex.I • cross (basis i) (realVector f) := by
  rw [square_null (show (-f) i = 0 by simp [hi]),realVector_neg]
  simp only [square,cross,Matrix.neg_vecMulVec,Matrix.vecMulVec_neg,neg_neg,← neg_add,smul_neg,
    sub_eq_add_neg]

/-- Together the even and odd parts of a null square. -/
theorem polar (h : Linear P)
    (hP : ∀ g : Fin N → ℝ, (∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1) → P (square (Circle.null i g)))
    (hi : f i = 0) (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 = 1) :
    P (square (basis i) - square (realVector f)) ∧ P (cross (basis i) (realVector f)) := by
  have h1 := hP _ hf
  have h2 := hP (-f) (by simpa only [Pi.neg_apply,neg_sq] using hf)
  rw [square_null hi] at h1
  rw [square_neg hi] at h2
  let A := square (basis i) - square (realVector f)
  let B := Complex.I • cross (basis i) (realVector f)
  have h3 := h.add h1 h2
  rw [show A+B+(A-B) = (2:ℂ) • A by rw [two_smul]; abel] at h3
  have h4 := h.sub h1 h2
  rw [show A+B-(A-B) = (2:ℂ) • B by rw [two_smul]; abel] at h4
  constructor
  · simpa only [inv_smul_smul₀ (two_ne_zero (α := ℂ))] using h.smul (2:ℂ)⁻¹ h3
  · simpa only [inv_smul_smul₀ (two_ne_zero (α := ℂ)),B,inv_smul_smul₀ Complex.I_ne_zero] using
      h.smul Complex.I⁻¹ (h.smul (2:ℂ)⁻¹ h4)

def bisector (a b : Fin N) (l : Fin N) : ℝ :=
  (√2)⁻¹ * (Duration.direction a true l + Duration.direction b true l)

theorem bisector_zero (hia : i ≠ a) (hib : i ≠ b) : bisector a b i = 0 := by
  simp [bisector,axis_zero hia,axis_zero hib]

theorem bisector_unit (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    ∑ c ∈ Finset.univ.erase i, bisector a b c ^ 2 = 1 := by
  rw [Finset.sum_eq_add_of_mem a b (Finset.mem_erase.mpr ⟨hia.symm,Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨hib.symm,Finset.mem_univ _⟩) hab]
  · simp [bisector,Duration.direction,hab,hab.symm,inv_pow,Real.sq_sqrt]
    norm_num
  · intro c _ h
    simp [bisector,axis_zero h.1,axis_zero h.2]

theorem bisector_square (a b : Fin N) :
    (2:ℂ) • square (realVector (bisector a b)) =
      square (basis a) + square (basis b) + cross (basis a) (basis b) := by
  have he : realVector (bisector a b) =
      (↑((√2)⁻¹ : ℝ) : ℂ) • (basis a + basis b) := by
    rw [← axis_complex a,← axis_complex b]
    ext
    simp [realVector,bisector]
  have h2 : (2:ℂ) * ((↑((√2)⁻¹ : ℝ) : ℂ) * ↑((√2)⁻¹ : ℝ)) = 1 := by
    norm_cast
    rw [← sq,inv_pow,Real.sq_sqrt zero_le_two,mul_inv_cancel₀ two_ne_zero]
  rw [he,square,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,smul_smul,smul_smul,mul_assoc,h2,one_smul]
  rw [square,square,cross,Matrix.add_vecMulVec,Matrix.vecMulVec_add,Matrix.vecMulVec_add]
  abel


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
