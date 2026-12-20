module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisReading
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ShearFinite
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SignDomination
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ShearLimit

/-! Two odd transverse coordinates give a vanishing polynomial wave. The
finite bound comes from the sign average followed by the same-site shear
inequality. See os/vector/shear.md (1) and longitudinal-zero/short.md, line 15. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open PolynomialField
open Critical.Charge (Residual)

variable {N : ℕ+} {x y z : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {F : Spin N → ℝ}

theorem degree_signReading (y z : Fin N) (hF : DegreeLE 2 F) :
    DegreeLE 4 (signReading y z F) :=
  ((degree_axisValue y).mul (degree_axisValue z)).mul hF

theorem HasWave.double_odd (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 4 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hF : DegreeLE 2 F) (hb : ∀ s, |F s| ≤ 1)
    (hinv : ∀ u v s, F (doubleFlip y z u v s) = F s) :
    W (signReading y z F) = 0 := by
  obtain ⟨j,hjx,hjy,hjz⟩ := exists_unused_axis hN x y z
  let u : Residual z j := ⟨x,hxz,hjx.symm⟩
  let v : Residual z j := ⟨y,hyz,hjy.symm⟩
  have huv : u ≠ v := fun e => hxy (congrArg Subtype.val e)
  let A : C(Spin N,ℝ) := ⟨_,continuous_signReading y z hF.isPolynomial.continuous⟩
  let Y : C(Spin N,ℝ) := ⟨_,(degree_axisValue y).isPolynomial.continuous⟩
  refine Sparse.wave_zero_of_fieldLaw hν (by omega) hβ hw A Y (degree_signReading y z hF) ?_
  intro T _ _ _ π H _ a
  exact ⟨integral_signReading_zero β π H hxy hxz hyz hinv 0,
    integral_fieldLaw_coord_zero β π H hxy 0,
    (integral_signReading_le hβ.le π H hxy hxz hyz hF.isPolynomial.continuous hb hinv 0 (π a)).trans
      (shear_fieldLaw_le hjz.symm hβ.le π H huv 0 (π a))⟩

theorem HasWave.double_odd_power (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 4 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (k : ℕ) (hk : k ≤ 2) :
    W (axisValue x ^ k * axisValue y * axisValue z) = 0 := by
  have hF : DegreeLE 2 (axisValue x ^ k) :=
    ((degree_axisValue x).pow k).mono (by omega)
  have hb (s : Spin N) : |(axisValue x ^ k) s| ≤ 1 := by
    rw [Pi.pow_apply,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_axisValue_le x s)
  have hz := hw.double_odd hν hN hβ hxy hxz hyz hF hb (fun u v s => by
    simp only [Pi.pow_apply,axisValue,doubleFlip_other hxy hxz])
  rw [show axisValue x ^ k * axisValue y * axisValue z =
      signReading y z (axisValue x ^ k) from by
    ext s
    simp only [Pi.mul_apply,signReading,axisValue]
    ring]
  exact hz

theorem HasWave.double_odd_square (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 4 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a : Fin N) :
    W (axisValue y * axisValue z * axisValue a ^ 2) = 0 := by
  have hF : DegreeLE 2 (axisValue a ^ 2) := (degree_axisValue a).pow 2
  have hb (s : Spin N) : |(axisValue a ^ 2) s| ≤ 1 := by
    rw [Pi.pow_apply,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_axisValue_le a s)
  refine hw.double_odd hν hN hβ hxy hxz hyz hF hb ?_
  intro u v s
  simp only [Pi.pow_apply,axisValue]
  by_cases hay : a = y
  · subst a
    rw [doubleFlip_first hyz]
    cases u <;> simp [ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.sign]
  by_cases haz : a = z
  · subst a
    rw [doubleFlip_second hyz]
    cases v <;> simp [ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.sign]
  rw [doubleFlip_other hay haz]

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
