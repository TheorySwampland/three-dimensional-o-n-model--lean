module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Joint

/-! The axial half-word moments, represented without a transverse
density. The nonnegative time restriction is used only here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

open Spectrum
variable {ν : Grid.Law} {t i : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Layer ν t H} {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    {J : Joint L K} {w : HalfWord t}

open Cone.Diagonal (axial)

theorem moment (J : Joint L K) (hi : i ≠ t) (w : HalfWord t) (n : ℕ) (j : ℤ) :
    (axial ν t i w n j : ℂ) =
      ∫ x, (J.level x : ℂ)^n * J.chi (along i j) x ∂J.μ (L.V w) := by
  let v := along t n + along i j
  have h : v t = n := by simp [v,along, hi.symm]
  have hv : 0 ≤ v t := h.symm ▸ Int.natCast_nonneg n
  have he := L.shift v hv w
  rw [h, Int.toNat_natCast, show L.U v = L.U (along i j) by
    rw [show v = along t n + along i j from rfl, L.U_add,L.U_along, one_mul]] at he
  rw [J.moment, he, L.pair, Spectrum.kernel]
  simp only [HalfWord.read_shift]
  rfl

def phase (J : Joint L K) (i : Fin 3) (k : ℤ) (x : K) : ℂ := J.chi (along i k) x

theorem phase_continuous (J : Joint L K) (i : Fin 3) (k : ℤ) : Continuous (phase J i k) :=
  (J.chi _).continuous

theorem phase_zero (J : Joint L K) (i : Fin 3) (x : K) : phase J i 0 x = 1 := by
  simp [phase, along, J.chi_zero]

theorem phase_unit (J : Joint L K) (i : Fin 3) (k : ℤ) (x : K) :
    ‖phase J i k x‖ = 1 := J.chi_norm _ _

theorem phase_add (J : Joint L K) (i : Fin 3) (k l : ℤ) (x : K) :
    phase J i (k+l) x = phase J i k x * phase J i l x := by
  rw [phase, along_add, J.chi_add]
  rfl

theorem phase_neg (J : Joint L K) (i : Fin 3) (k : ℤ) (x : K) :
    phase J i (-k) x = conj (phase J i k x) := by
  have he : along i (-k) = -along i k := by
    funext j
    by_cases h : j = i <;> simp [along, h]
  rw [phase, he, J.chi_neg]
  rfl

def cosine (J : Joint L K) (i : Fin 3) (x : K) : ℝ := (phase J i 1 x).re

theorem cosine_continuous (J : Joint L K) (i : Fin 3) : Continuous (cosine J i) :=
  Complex.continuous_re.comp (phase_continuous J i 1)

theorem cosine_range (J : Joint L K) (i : Fin 3) (x : K) :
    cosine J i x ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (phase_unit J i 1 x))

theorem cosine_next (J : Joint L K) (i : Fin 3) (j : ℤ) (x : K) :
    (cosine J i x : ℂ) * phase J i j x =
      (phase J i (j+1) x + phase J i (j-1) x) / 2 := by
  rw [phase_add, sub_eq_add_neg, phase_add, phase_neg, ← mul_add,
    Complex.add_conj, cosine]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial
end
