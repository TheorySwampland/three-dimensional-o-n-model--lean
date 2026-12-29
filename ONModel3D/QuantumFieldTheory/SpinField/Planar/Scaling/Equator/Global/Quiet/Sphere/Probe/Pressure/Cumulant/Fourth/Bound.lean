module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure.Cumulant.Fourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each partition in the fourth cumulant is bounded by a product of
raw moment estimates whose total degree is four. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Real

private theorem abs_mul_bound {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem fourthCumulant_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Q : FieldLaw 2} {q u f g k : RealTest} {R A B C D : ℝ},
      FirstZero.RegularLaw Q → Collision.Window q → Collision.Window u → Collision.Window f →
      Collision.Window g → Collision.Window k → (Collision.moment Q [q] [q]).re ≤ R^2 →
      (Collision.moment Q [u] [u]).re ≤ A^2 → (Collision.moment Q [f] [f]).re ≤ B^2 →
      (Collision.moment Q [g] [g]).re ≤ C^2 → (Collision.moment Q [k] [k]).re ≤ D^2 →
      1 ≤ R → 0 < A → 0 < B → 0 < C → 0 < D → 1 ≤ partition Q q →
      |fourthCumulant Q q u f g k| ≤ K*R^4*A*B*C*D := by
  obtain ⟨K₁,hK₁,h1⟩ := rawMoment_bound 1 (by decide)
  obtain ⟨K₂,hK₂,h2⟩ := rawMoment_bound 2 (by decide)
  obtain ⟨K₃,hK₃,h3⟩ := rawMoment_bound 3 (by decide)
  obtain ⟨K₄,hK₄,h4⟩ := rawMoment_bound 4 (by decide)
  refine ⟨K₄+4*K₁*K₃+3*K₂^2+12*K₂*K₁^2+6*K₁^4,by positivity,
    fun {Q q u f g k R A B C D} hr hq hu hf hg hk hq₂ hu₂ hf₂ hg₂ hk₂ hR hA hB hC hD hZ => ?_⟩
  let W := R^4*A*B*C*D
  have hmean (v : RealTest) (a : ℝ) (hv : Collision.Window v) (ha : 0 < a)
      (hv₂ : (Collision.moment Q [v] [v]).re ≤ a^2) : |mean Q q v| ≤ K₁*R*a := by
    simpa [rawMoment,mean] using h1 hr hq hq₂ hR hZ [(v,a)] rfl
      (by simpa using hv) (by simpa using ha) (by simpa using hv₂)
  have hpair (v w : RealTest) (a b : ℝ) (hv : Collision.Window v) (hw : Collision.Window w)
      (ha : 0 < a) (hb : 0 < b) (hv₂ : (Collision.moment Q [v] [v]).re ≤ a^2)
      (hw₂ : (Collision.moment Q [w] [w]).re ≤ b^2) :
      |rawMoment Q q [v,w]| ≤ K₂*R^2*(a*b) := by
    simpa using h2 hr hq hq₂ hR hZ [(v,a),(w,b)] rfl
      (by simp [hv,hw]) (by simp [ha,hb]) (by simp [hv₂,hw₂])
  have htrip (v w z : RealTest) (a b d : ℝ)
      (hv : Collision.Window v) (hw : Collision.Window w) (hz : Collision.Window z)
      (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hv₂ : (Collision.moment Q [v] [v]).re ≤ a^2)
      (hw₂ : (Collision.moment Q [w] [w]).re ≤ b^2) (hz₂ : (Collision.moment Q [z] [z]).re ≤ d^2) :
      |rawMoment Q q [v,w,z]| ≤ K₃*R^3*(a*(b*d)) := by
    simpa using h3 hr hq hq₂ hR hZ [(v,a),(w,b),(z,d)] rfl
      (by simp [hv,hw,hz]) (by simp [ha,hb,hd]) (by simp [hv₂,hw₂,hz₂])
  have hfour : |rawMoment Q q [u,f,g,k]| ≤ K₄*W := by
    simpa [W,mul_assoc] using h4 hr hq hq₂ hR hZ [(u,A),(f,B),(g,C),(k,D)] rfl
      (by simp [hu,hf,hg,hk]) (by simp [hA,hB,hC,hD]) (by simp [hu₂,hf₂,hg₂,hk₂])
  have hU := hmean u A hu hA hu₂
  have hF := hmean f B hf hB hf₂
  have hG := hmean g C hg hC hg₂
  have hK := hmean k D hk hD hk₂
  have hUF := hpair u f A B hu hf hA hB hu₂ hf₂
  have hUG := hpair u g A C hu hg hA hC hu₂ hg₂
  have hUK := hpair u k A D hu hk hA hD hu₂ hk₂
  have hFG := hpair f g B C hf hg hB hC hf₂ hg₂
  have hFK := hpair f k B D hf hk hB hD hf₂ hk₂
  have hGK := hpair g k C D hg hk hC hD hg₂ hk₂
  have hUFG := htrip u f g A B C hu hf hg hA hB hC hu₂ hf₂ hg₂
  have hUFK := htrip u f k A B D hu hf hk hA hB hD hu₂ hf₂ hk₂
  have hUGK := htrip u g k A C D hu hg hk hA hC hD hu₂ hg₂ hk₂
  have hFGK := htrip f g k B C D hf hg hk hB hC hD hf₂ hg₂ hk₂
  have b0 := abs_le.mp hfour
  have bU := abs_le.mp (show |mean Q q u * rawMoment Q q [f,g,k]| ≤ K₁*K₃*W from
    (abs_mul_bound hU hFGK).trans_eq (by dsimp only [W]; ring))
  have bF := abs_le.mp (show |mean Q q f * rawMoment Q q [u,g,k]| ≤ K₁*K₃*W from
    (abs_mul_bound hF hUGK).trans_eq (by dsimp only [W]; ring))
  have bG := abs_le.mp (show |mean Q q g * rawMoment Q q [u,f,k]| ≤ K₁*K₃*W from
    (abs_mul_bound hG hUFK).trans_eq (by dsimp only [W]; ring))
  have bK := abs_le.mp (show |mean Q q k * rawMoment Q q [u,f,g]| ≤ K₁*K₃*W from
    (abs_mul_bound hK hUFG).trans_eq (by dsimp only [W]; ring))
  have bUF_GK := abs_le.mp (show |rawMoment Q q [u,f] * rawMoment Q q [g,k]| ≤ K₂^2*W from
    (abs_mul_bound hUF hGK).trans_eq (by dsimp only [W]; ring))
  have bUG_FK := abs_le.mp (show |rawMoment Q q [u,g] * rawMoment Q q [f,k]| ≤ K₂^2*W from
    (abs_mul_bound hUG hFK).trans_eq (by dsimp only [W]; ring))
  have bUK_FG := abs_le.mp (show |rawMoment Q q [u,k] * rawMoment Q q [f,g]| ≤ K₂^2*W from
    (abs_mul_bound hUK hFG).trans_eq (by dsimp only [W]; ring))
  have bUF := abs_le.mp (show |rawMoment Q q [u,f] * mean Q q g * mean Q q k| ≤ K₂*K₁^2*W from
    (abs_mul_bound (abs_mul_bound hUF hG) hK).trans_eq (by dsimp only [W]; ring))
  have bUG := abs_le.mp (show |rawMoment Q q [u,g] * mean Q q f * mean Q q k| ≤ K₂*K₁^2*W from
    (abs_mul_bound (abs_mul_bound hUG hF) hK).trans_eq (by dsimp only [W]; ring))
  have bUK := abs_le.mp (show |rawMoment Q q [u,k] * mean Q q f * mean Q q g| ≤ K₂*K₁^2*W from
    (abs_mul_bound (abs_mul_bound hUK hF) hG).trans_eq (by dsimp only [W]; ring))
  have bFG := abs_le.mp (show |rawMoment Q q [f,g] * mean Q q u * mean Q q k| ≤ K₂*K₁^2*W from
    (abs_mul_bound (abs_mul_bound hFG hU) hK).trans_eq (by dsimp only [W]; ring))
  have bFK := abs_le.mp (show |rawMoment Q q [f,k] * mean Q q u * mean Q q g| ≤ K₂*K₁^2*W from
    (abs_mul_bound (abs_mul_bound hFK hU) hG).trans_eq (by dsimp only [W]; ring))
  have bGK := abs_le.mp (show |rawMoment Q q [g,k] * mean Q q u * mean Q q f| ≤ K₂*K₁^2*W from
    (abs_mul_bound (abs_mul_bound hGK hU) hF).trans_eq (by dsimp only [W]; ring))
  have bMeans := abs_le.mp (show |mean Q q u * mean Q q f * mean Q q g * mean Q q k| ≤ K₁^4*W from
    (abs_mul_bound (abs_mul_bound (abs_mul_bound hU hF) hG) hK).trans_eq
      (by dsimp only [W]; ring))
  have hb : |fourthCumulant Q q u f g k| ≤
      K₄*W + 4*(K₁*K₃*W) + 3*(K₂^2*W) + 12*(K₂*K₁^2*W) + 6*(K₁^4*W) := by
    unfold fourthCumulant
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [b0.1,bU.2,bF.2,bG.2,bK.2,bUF_GK.2,bUG_FK.2,bUK_FG.2,
        bUF.1,bUG.1,bUK.1,bFG.1,bFK.1,bGK.1,bMeans.2]
    · linarith only [b0.2,bU.1,bF.1,bG.1,bK.1,bUF_GK.1,bUG_FK.1,bUK_FG.1,
        bUF.2,bUG.2,bUK.2,bFG.2,bFK.2,bGK.2,bMeans.1]
  exact hb.trans_eq (by dsimp only [W]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
