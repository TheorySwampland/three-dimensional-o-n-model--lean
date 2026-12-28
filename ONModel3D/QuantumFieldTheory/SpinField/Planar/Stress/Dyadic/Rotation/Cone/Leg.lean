module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Scale

/-! # Compression of a genuine two-sided heat estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open scoped CStarAlgebra ComplexConjugate
variable {K H : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {C R : ℝ} {z t x y : ℂ}

open NonGaussian Threshold Real

variable {ν : Grid.Law} {A γ η b : ℝ}

/-- The normalized cost of a magnetic insertion with the same number of
heat steps retained on both sides. -/
def leg (A γ η b : ℝ) : ℝ :=
  (A * (64 : ℝ) ^ (3/2:ℝ)) * (γ*η)^(-(3/2:ℝ)) * exp (3*|b|/2)

theorem unit_le_leg (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) (hA : 0 ≤ A)
    (hh : 64 ≤ R * γ * η * exp (-|b|)) :
    magneticUnit ν R * (A * sqrt (boxDensity ν (reserve R γ η b))) ≤ leg A γ η b := by
  have hs := reserve_le_scale hR hγ hγ' hη hη' b
  have he := (magneticUnit_mul_density hν hR (reserve_pos hh) hs).trans
    (reserve_power hR hγ hη hh)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left he hA).trans_eq (by unfold leg; ring)

/-- At scale `s` take the actual two-sided sandwich. `U` can describe
the full heat powers or their low-energy compression. -/
def Magnetic (ν : Grid.Law) (A : ℝ) (U : ℕ → H →L[ℂ] H)
    (M : Fin 2 → H →L[ℂ] H) : Prop :=
  ∀ (i : Fin 2) (s : ℕ), 1 ≤ s →
    ‖U s * M i * U s‖ ≤ A * sqrt (boxDensity ν s)

omit [CompleteSpace H] in
theorem Magnetic.normalized {U : ℕ → H →L[ℂ] H} {M : Fin 2 → H →L[ℂ] H}
    (hm : Magnetic ν A U M) (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) (hA : 0 ≤ A)
    (hh : 64 ≤ R * γ * η * exp (-|b|)) (i : Fin 2) :
    let s := reserve R γ η b
    ‖U s * ((magneticUnit ν R : ℂ) • M i) * U s‖ ≤ leg A γ η b := by
  intro s
  rw [mul_smul_comm, smul_mul_assoc, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (magneticUnit_nonneg ν hR.le)]
  exact (mul_le_mul_of_nonneg_left (hm i s (reserve_pos hh))
    (magneticUnit_nonneg ν hR.le)).trans (unit_le_leg hν hR hγ hγ' hη hη' hA hh)

theorem Magnetic.compress {T : H →L[ℂ] H} {M : Fin 2 → H →L[ℂ] H}
    (hm : Magnetic ν A (fun s => T^s) M)
    (D : Modes K C R) (P : Rep K H)
    (hl : ∀ s : ℕ, P 1 * T^s = D.heat P s) (hr : ∀ s : ℕ, T^s * P 1 = D.heat P s) :
    Magnetic ν A (D.heat P) M := by
  intro i s hs
  have hp : ‖P 1‖ ≤ 1 := by rw [← D.heat_zero P]; exact D.norm_heat_le P _
  have he : D.heat P s * M i * D.heat P s = P 1 * (T^s * M i * T^s) * P 1 := by
    calc
      _ = (P 1 * T^s) * M i * (T^s * P 1) := by rw [hl,hr]
      _ = _ := by simp only [mul_assoc]
  rw [he]
  refine (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hp).trans ?_)
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hp).trans (hm i s hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
