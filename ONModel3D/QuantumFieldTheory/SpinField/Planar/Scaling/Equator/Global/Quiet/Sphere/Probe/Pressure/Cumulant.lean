module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure.Cumulant.Bound
import Mathlib.Tactic.Ring

/-! Combine the first three tilted moment bounds in the third cumulant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Real

private theorem abs_cumulant_le (Q : FieldLaw 2) (q f g k : RealTest) :
    |cumulant Q q f g k| ≤
      |rawMoment Q q [f,g,k]| + |mean Q q f| * |rawMoment Q q [g,k]| +
        |mean Q q g| * |rawMoment Q q [f,k]| + |mean Q q k| * |rawMoment Q q [f,g]| +
          2 * |mean Q q f| * |mean Q q g| * |mean Q q k| := by
  unfold cumulant
  let T := rawMoment Q q [f,g,k]
  let U := mean Q q f * rawMoment Q q [g,k]
  let V := mean Q q g * rawMoment Q q [f,k]
  let W := mean Q q k * rawMoment Q q [f,g]
  let X := 2 * mean Q q f * mean Q q g * mean Q q k
  calc
    |T-U-V-W+X| ≤ |T-U-V-W| + |X| := abs_add_le _ _
    _ ≤ |T-U-V| + |W| + |X| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ |T-U| + |V| + |W| + |X| := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    _ ≤ |T| + |U| + |V| + |W| + |X| :=
      add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl
    _ = _ := by simp only [T,U,V,W,X,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

theorem cumulant_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Q : FieldLaw 2} {q f g k : RealTest} {R A B C : ℝ},
      FirstZero.RegularLaw Q → Collision.Window q → Collision.Window f → Collision.Window g →
      Collision.Window k → (Collision.moment Q [q] [q]).re ≤ R^2 →
      (Collision.moment Q [f] [f]).re ≤ A^2 → (Collision.moment Q [g] [g]).re ≤ B^2 →
      (Collision.moment Q [k] [k]).re ≤ C^2 →
      1 ≤ R → 0 < A → 0 < B → 0 < C → 1 ≤ partition Q q →
      |cumulant Q q f g k| ≤ K*R^3*A*B*C := by
  obtain ⟨K₁,hK₁,h1⟩ := rawMoment_bound 1 (by decide)
  obtain ⟨K₂,hK₂,h2⟩ := rawMoment_bound 2 (by decide)
  obtain ⟨K₃,hK₃,h3⟩ := rawMoment_bound 3 (by decide)
  refine ⟨K₃+3*K₁*K₂+2*K₁^3,by positivity,
    fun {Q q f g k R A B C} hr hq hf hg hk hq₂ hf₂ hg₂ hk₂ hR hA hB hC hZ => ?_⟩
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hmean (u : RealTest) (a : ℝ) (hu : Collision.Window u) (ha : 0 < a)
      (h₂ : (Collision.moment Q [u] [u]).re ≤ a^2) : |mean Q q u| ≤ K₁*R*a := by
    simpa [rawMoment,mean] using h1 hr hq hq₂ hR hZ [(u,a)] rfl
      (by simpa using hu) (by simpa using ha) (by simpa using h₂)
  have hpair (u v : RealTest) (a b : ℝ) (hu : Collision.Window u) (hv : Collision.Window v)
      (ha : 0 < a) (hb : 0 < b) (hu₂ : (Collision.moment Q [u] [u]).re ≤ a^2)
      (hv₂ : (Collision.moment Q [v] [v]).re ≤ b^2) :
      |rawMoment Q q [u,v]| ≤ K₂*R^2*(a*b) := by
    simpa using h2 hr hq hq₂ hR hZ [(u,a),(v,b)] rfl
      (by simp [hu,hv]) (by simp [ha,hb]) (by simp [hu₂,hv₂])
  have htriple : |rawMoment Q q [f,g,k]| ≤ K₃*R^3*(A*(B*C)) := by
    simpa using h3 hr hq hq₂ hR hZ [(f,A),(g,B),(k,C)] rfl
      (by simp [hf,hg,hk]) (by simp [hA,hB,hC]) (by simp [hf₂,hg₂,hk₂])
  have heF := hmean f A hf hA hf₂
  have heG := hmean g B hg hB hg₂
  have heK := hmean k C hk hC hk₂
  have heFG := hpair f g A B hf hg hA hB hf₂ hg₂
  have heFK := hpair f k A C hf hk hA hC hf₂ hk₂
  have heGK := hpair g k B C hg hk hB hC hg₂ hk₂
  refine (abs_cumulant_le Q q f g k).trans ?_
  calc
    _ ≤ K₃*R^3*(A*(B*C)) + (K₁*R*A)*(K₂*R^2*(B*C)) +
        (K₁*R*B)*(K₂*R^2*(A*C)) + (K₁*R*C)*(K₂*R^2*(A*B)) +
          2*(K₁*R*A)*(K₁*R*B)*(K₁*R*C) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
