module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Gaps
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Stride
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Rate
import Mathlib.Tactic.Ring

/-! # Uniform gap sizes for the two tilted slopes and the ordinary time gap -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

private theorem gaps_of_radius {n d r b : ℕ} {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hn : 0 < n) (hr : 0 < r) (hb : (r : ℝ) + d*((n : ℝ)/q) ≤ b) :
    Gaps n d r b b q := by
  refine ⟨hr,hq',⟨(n : ℝ)/q,div_pos (Nat.cast_pos.mpr hn) hq,?_,hb,hb⟩⟩
  rw [mul_comm q, div_mul_cancel₀ _ hq.ne']

/-- Fixed size ratios leave sufficient analytic radius at either tilted
slope chosen by the stride argument, and at the ordinary time slope. -/
theorem parameters (H : ℕ) (hH : 0 < H) :
    ∃ S J : ℕ, 1000 ≤ S ∧ 2 ≤ J ∧
      ∀ m R : ℕ, 0 < m → J*m ≤ R →
        (∀ p : ℕ, 16*S ≤ p → p ≤ 256^16*(16*S) →
          20*p*m ≤ R ∧ Gaps (2*m) p (2*m) R R fraction ∧
            Gaps (2*m) (4*p) (2*m) R R fraction) ∧
        Gaps (100*m) 2 (2*m) (S*m) (S*m) (Real.exp (-(4000*(H : ℝ)))) := by
  let q := Real.exp (-(4000*(H : ℝ)))
  have hq : 0 < q := Real.exp_pos _
  have hq' : q ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (Nat.cast_pos.mpr hH).le))
  obtain ⟨S,hS⟩ := exists_nat_ge (max (1000 : ℝ) (2+200/q))
  have hS₀ : (1000 : ℝ) ≤ S := (le_max_left _ _).trans hS
  have hSq : 2+200/q ≤ S := (le_max_right _ _).trans hS
  let P := 256^16*(16*S)
  obtain ⟨J,hJ⟩ := exists_nat_ge (max (2 : ℝ) (max (20*(P : ℝ)) (2+8*(P : ℝ)/fraction)))
  have hJ₀ : (2 : ℝ) ≤ J := (le_max_left _ _).trans hJ
  have hJP : 20*(P : ℝ) ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have hJq : 2+8*(P : ℝ)/fraction ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
  refine ⟨S,J,by exact_mod_cast hS₀,by exact_mod_cast hJ₀,fun m R hm hR => ?_⟩
  have hm₂ : 0 < 2*m := Nat.mul_pos (by decide) hm
  have hm₀ : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hJR : (J : ℝ)*m ≤ R := by exact_mod_cast hR
  constructor
  · intro p _ hp
    have hpP : (p : ℝ) ≤ P := by exact_mod_cast hp
    have hstride : 20*p ≤ J := by
      exact_mod_cast (mul_le_mul_of_nonneg_left hpP (by norm_num : (0 : ℝ) ≤ 20)).trans hJP
    have hgap (d : ℕ) (hd : d ≤ 4*p) : Gaps (2*m) d (2*m) R R fraction := by
      apply gaps_of_radius fraction_pos (fraction_le.trans (by norm_num)) hm₂ hm₂
      have hdP : (d : ℝ) ≤ 4*P :=
        (by exact_mod_cast hd : (d : ℝ) ≤ 4*p).trans
          (mul_le_mul_of_nonneg_left hpP (by norm_num))
      push_cast
      calc
        _ ≤ 2*(m : ℝ) + (4*(P : ℝ))*(2*(m : ℝ)/fraction) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hdP
            (div_nonneg (mul_nonneg zero_le_two hm₀) fraction_pos.le))
        _ = (2+8*(P : ℝ)/fraction)*m := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hJq hm₀).trans hJR
    exact ⟨(Nat.mul_le_mul_right m hstride).trans hR,hgap p (by omega),hgap (4*p) le_rfl⟩
  · change Gaps (100*m) 2 (2*m) (S*m) (S*m) q
    apply gaps_of_radius hq hq' (Nat.mul_pos (by decide) hm) hm₂
    push_cast
    calc
      _ = (2+200/q)*(m : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSq hm₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
