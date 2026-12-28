module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Pair

/-! Normalize the marker once at the ordinary letter law. This
forces the same constant matrix in every complex truncation.
All higher corrections are finite polynomials in probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Terminal Module MvPowerSeries
open Reference (Letters)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)

variable {ι A : Type} {F : ι → MvPowerSeries ι ℝ} {n M : ℕ}

theorem constant_project (hz : ∀ i, constantCoeff (F i) = 0)
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (x : QuotientRing ι F M) :
    Jet.constant ℂ n (ψ x).val = (residue F M hz x : ℂ) := by
  let α := residue F M hz
  let β := (RealJet.residue n).comp ψ
  let I := RingHom.ker α.toRingHom
  let c := algebraMap ℝ (QuotientRing ι F M) (α x)
  have h : x - c ∈ I := by
    change α (x-c) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (α.commutes _).symm
  have he : (x-c)^(M+1) = 0 := by
    have hi := Ideal.pow_mem_pow h (M+1)
    rw [show I^(M+1) = ⊥ from residue_nil F M hz] at hi
    exact hi
  have hk := congrArg β he
  rw [map_pow,map_zero] at hk
  have hβ := eq_zero_of_pow_eq_zero hk
  rw [map_sub,sub_eq_zero] at hβ
  rw [RealJet.constant_val]
  exact congrArg Complex.ofReal (hβ.trans (β.commutes _))

variable [MeasurableSpace A] [DecidableEq ι]

def calibrate (q : Letters A) (p : Pattern A → MvPowerSeries ι ℝ)
    (F : ι → MvPowerSeries ι ℝ) (M : ℕ) (W : Table ι (Scalar.Probe A)) :
    Table ι (QuotientRing ι F M) :=
  fun i j => Detector.corrected q p F M (if i = j then 1 else 0) (W i j)

theorem calibration (q : Letters A) (p : Pattern A → MvPowerSeries ι ℝ)
    (hz : ∀ i, constantCoeff (F i) = 0) (hp : ∀ a, constantCoeff (p a) = frequency q a)
    (W : Table ι (Scalar.Probe A)) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (i j : ι) :
    Jet.constant ℂ n (project ψ (calibrate q p F M W) i j) = if i = j then 1 else 0 := by
  rw [project,constant_project hz,calibrate,Detector.corrected]
  simp only [map_add,map_sub,AlgHom.commutes,Scalar.evaluate_base p F M hz q hp,
    Algebra.algebraMap_self_apply,sub_self,add_zero]
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
