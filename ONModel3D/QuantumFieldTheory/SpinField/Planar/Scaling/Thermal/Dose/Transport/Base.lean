module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Propagate

/-! The sharp single-label estimate propagated from the first valid
wall. Both transfers are applied to genuine critical observables. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest Prediction Finset Filter MeasureTheory Stress.Fixed NonGaussian
open Stress.Fixed.Construction (cubeWall freeCube prediction_le_integral)
open Stress.Fixed.Construction.WallGate (Cost)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {k M R L : ℕ} {a U C c W : ℝ}

theorem base (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (ha : 0 ≤ a) (hU : 0 ≤ U) (hp : Point ν T M R 1 U) (hW : Control ν a W)
    (hk : 2 ≤ k) (hc : 0 < c) (hw : Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) c)
    (hC : 0 < C) (hf : Flow ν L C) (hl : L ≤ k) :
    Sharp ν T M R 1 k a (loss c C * (U * (W * mark k a 1))) := by
  intro I _ _ x q _ flag j A hA z hz m hm _
  have he := eq_singleton_iff_unique_mem.mpr
    (show z ∈ A ∧ ∀ i ∈ A, i = z from
      ⟨hz,fun _ hi => card_le_one.mp hA _ hi _ hz⟩)
  subst A
  let t : Cumulant.Tree I := ⟨z,id,fun _ => 0⟩
  have ht : t.Fits {z} := by simp [Tree.Fits,t]
  have hprod : t.product R a x {z} = 1 := by simp [Tree.product,Tree.link,t]
  have hgap (i) (hi : i ∈ ({z} : Finset I)) : gap (x i) (x z) ≤ ↑(k / 2 : ℕ) := by
    rw [mem_singleton.mp hi]
    simpa [gap] using (Nat.cast_le.mpr (show 1 ≤ k / 2 by omega) :
      ((1:ℕ) : ℝ) ≤ ↑(k / 2 : ℕ))
  have hk' : 0 < k := by omega
  have hb := body_bounded ν T M R 1 x q flag j {z} z
  have hu := mul_nonneg hU (mul_nonneg (zero_le_one.trans hW.one)
    (show 0 ≤ mark k a 1 from (Real.exp_pos _).le))
  refine ⟨t,ht,?_⟩
  rw [hprod,mul_one]
  refine hf.propagate hν hC hc hu hw hR hk' hl hm hb (body_depends hgap)
    (body_mode hν (singleton_nonempty z) hA hgap) ?_
  refine (prediction_le_integral hk' hb.1 (hb.integrable _)).trans ?_
  have hi := integral_mono (hb.integrable (freeCube k)).abs (integrable_const _)
    (hp x q flag j z)
  rw [integral_const,probReal_univ,one_smul] at hi
  refine hi.trans ((mul_le_mul_of_nonneg_left
    (hW.compare hν ha hR zero_lt_one hk' _) hU).trans_eq ?_)
  rw [Nat.cast_one]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
