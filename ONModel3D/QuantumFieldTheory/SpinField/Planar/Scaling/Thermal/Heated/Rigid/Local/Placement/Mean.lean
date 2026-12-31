module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement.Unit

/-! A small bond response controls the mean absolute discrepancy on any fixed
fractional window. The threshold may depend on this fraction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Filter Stress Finset
open NonGaussian (betaChi)
open Length.Weak (level level_pos)
open Heated.Insertion (Base)
open scoped BigOperators

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {t ε M : ℝ}

private theorem payment {A C D P L B N F U W : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hD : 0 < D) (hM : 0 < M)
    (hP : 0 < P) (hN : 0 < N) (hε : 0 < ε)
    (hB : B ≤ (ε^2/(A*D*M*C^2))*P*N)
    (hF : 0 ≤ F) (hF' : F ≤ D*P)
    (hU : U^4 ≤ C*L^4)
    (hw : W^2 ≤ A*B*F*(M*N)*(U^2)^4) :
    W ≤ ε*L^4*P*N := by
  refine le_of_sq_le_sq (hw.trans ?_) (by positivity)
  have hu : (U^2)^4 ≤ (C*L^4)^2 := by
    rw [show (U^2)^4 = (U^4)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) hU 2
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hB hA.le) hF' hF (by positivity))
      (mul_pos hM hN).le) hu (by positivity) (by positivity)) ?_
  exact le_of_eq (by field_simp)

theorem mean_small (b : Base ν S hS p) (ht : 0 < t) (hM : 0 < M) (hε : 0 < ε) :
    ∃ c₀ > (0:ℝ), ∀ n l : ℕ, 2 ≤ l → 2*l+1 ≤ n → t*n ≤ (l:ℝ) →
    let β := temperature betaChi (Unit.T ν) n 1
    (n:ℝ) * m β ≤ 1 → ∀ μ q R N, Data β μ q R M N →
      ∀ x y z, Mark.triple R l x y z → ∀ j : Fin 3,
      outer μ q (bondValue 2 (z,j)) ≤ c₀ * Unit.p ν n * N →
      (𝔼 u : ↥(box l), 𝔼 v : ↥(box l),
        |Mark.gap μ q z j (dipole (x+u.val) (y+v.val))|) ≤
          ε * level β n ^ 4 * Unit.p ν n * N := by
  obtain ⟨A,hA,ha⟩ := Higher.marked
  obtain ⟨C,D,hC,hD,hu⟩ := unit_bound b ht
  refine ⟨ε^2/(A*D*M*C^2),by positivity,?_⟩
  intro n l hl hn ht' β hm μ q R N d x y z hz j hb
  have hv := Length.in_band d.row.band
  have hs : (2*l:ℝ) * m β ≤ 1 := by
    have hh := Length.window_mono hv (show 2*l ≤ n by omega) hm
    push_cast at hh
    exact hh
  have hw := ha _ _ d.row _ _ _ d.large hl hs (mul_pos hM d.positive).le q d.charge
    d.reader d.marked x y z hz j
  have h₁ := (hu n l (by omega) (by omega) ht' μ d.row).1
  have h₂ := (hu n (2*l+1) (by omega) hn
    (ht'.trans (Nat.cast_le.mpr (by omega))) μ d.row).2 j
  exact payment hA hC hD hM (Unit.p_pos b.free n) d.positive hε hb
    (Truncate.high_nonneg ..) h₂.bound h₁ hw

theorem at_center {f : Site → Site → ℝ} {a b : ℝ} {l : ℕ}
    (h : ∀ u ∈ box l, ∀ v ∈ box l, |f 0 0-f u v| ≤ a)
    (hm : (𝔼 u : ↥(box l), 𝔼 v : ↥(box l), |f u.val v.val|) ≤ b) :
    |f 0 0| ≤ a+b := by
  let _ : Nonempty ↥(box l) := ⟨⟨0,mem_box_norm.mpr (by simp)⟩⟩
  have hi (u v : ↥(box l)) : |f 0 0|-a ≤ |f u.val v.val| := by
    linarith only [abs_sub_abs_le_abs_sub (f 0 0) (f u.val v.val),h _ u.property _ v.property]
  have hb : |f 0 0|-a ≤ b := by
    refine le_trans ?_ hm
    have hh := expect_le_expect (s := univ) fun (u : ↥(box l)) _ =>
      expect_le_expect (s := univ) fun (v : ↥(box l)) _ => hi u v
    simpa only [Fintype.expect_const] using hh
  linarith only [hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement
