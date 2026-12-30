module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark.Scale

/-! The normalized discrepancy of the two placements is small in
mean when the normalized response of the bond is small. The scale
of the norm on readings need not equal the scale of the units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark

open Critical Finset Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Detect (Row prediction)
open Length.Weak (level)
open Insertion (Base centered)
open scoped BigOperators

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {K : ℕ}

def discrepancy (μ : Collision.State) (p : Charge Site) (w P N : ℝ)
    (z : Site) (j : Fin 3) (x y : Site) : ℝ :=
  w^4 * gap μ p z j (dipole x y) / (P*N)

private theorem scalar {w P N h b a x A B C : ℝ}
    (hw : 0 < w) (hP : 0 < P) (hN : 0 < N) (hA : 0 < A) (hB : 0 < B)
    (ha : w^2 * a^2 ≤ C) (hb : b ≤ B*P)
    (hx : x^2 ≤ A * h * b * N * (a^2)^4) (hh : 0 ≤ h) :
    (w^4 * x / (P*N))^2 ≤ A * B * C^4 * (h / (P*N)) := by
  have hu := pow_le_pow_left₀ (by positivity) ha 4
  rw [div_pow,mul_pow,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (w^4)^2 * (A * h * (B*P) * N * (a^2)^4) :=
      mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) hN.le)
        (by positivity))) (by positivity)
    _ = A * B * h * (P*N) * (w^2 * a^2)^4 := by ring
    _ ≤ A * B * h * (P*N) * C^4 := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by field_simp

theorem estimate (b : Base ν S hS f) (hK : 0 < K) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ᶠ R : ℕ in atTop, ∀ hR : 0 < R, ∀ n r L : ℕ,
      2 ≤ r → 2*r+1 ≤ R → R ≤ K*r → (R:ℝ) ≤ κ*n → 0 < L →
      ∀ μ, Row (temperature betaChi (Unit.T ν) n 1) μ →
      (2*r:ℝ) * m (temperature betaChi (Unit.T ν) n 1) ≤ 1 →
      ∀ p N, 0 < readCharge μ p → 0 < N →
        Reader (temperature betaChi (Unit.T ν) n 1) L (outer μ p) →
        Bounded (temperature betaChi (Unit.T ν) n 1) (outer μ p) L N →
        ∀ u v z, triple L r u v z → ∀ j : Fin 3,
          let w := (probeUnit ν S f (reciprocal R hR)).val
          let P := Unit.p ν R
          (𝔼 x : ↥(box r), 𝔼 y : ↥(box r),
            |discrepancy μ p w P N z j (u+x.val) (v+y.val)|)^2 ≤
              C * (outer μ p (bondValue 2 (z,j)) / (P*N)) := by
  obtain ⟨A,hA,ht⟩ := placement_bound
  obtain ⟨B,κ,hB,hκ,hb⟩ := factor_bound b hK
  obtain ⟨D,hD,hs⟩ := scale_bound b hK
  refine ⟨A*B*D^4,κ,by positivity,hκ,?_⟩
  filter_upwards [hs] with R h hR n r L hr hr' hk hn hL μ hμ hm p N hp hN hl hu u v z hz j
  intro w P
  let β := temperature betaChi (Unit.T ν) n 1
  have hw : 0 < w := (probeUnit ..).property
  have hP : 0 < P := Unit.p_pos b.free _
  have ha := h hR β μ hμ r (by omega) (by omega) hk
  have hc := hb n R (2*r+1) (by omega) hr'
    (hk.trans (Nat.mul_le_mul_left K (by omega))) hn μ hμ j
  have hs' := ht β μ hμ L r N hL hr hm hN.le p hp hl hu u v z hz j
  have h₀ : 0 ≤ outer μ p (bondValue 2 (z,j)) := by
    rw [← Heat.cosine_bond (z,j)]
    exact outer_nonneg hμ hp _
  simp only [discrepancy,abs_div,abs_mul,abs_of_pos (pow_pos hw 4),abs_of_pos (mul_pos hP hN),
    ← expect_div,← mul_expect]
  exact scalar hw hP hN hA hB ha hc hs' h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark
end
