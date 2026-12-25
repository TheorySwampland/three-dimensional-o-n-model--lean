module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Definition
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The remaining angular terms of summable/laplacian.md. Cubic symmetry and
the frequencies zero and four in one coordinate plane leave three constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open QFTInfra.Foundation

variable {B : Point 2 → ℝ}

/-- The second symmetric function of the squares of the coordinates. -/
def pairs (x : Point 2) : ℝ := x 0^2 * x 1^2 + x 1^2 * x 2^2 + x 2^2 * x 0^2

/-- The product of the squares of the coordinates. -/
def triple (x : Point 2) : ℝ := x 0^2 * x 1^2 * x 2^2

theorem Homogeneous.square (h : Homogeneous B) {x y : Point 2} (he : ∀ i, x i^2 = y i^2) :
    B x = B y := by
  have hs (i : Fin 3) (z : Point 2) (hz : z i^2 = y i^2) :
      B z = B (Function.update z i (y i)) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with hi|hi
    · rw [← hi,Function.update_eq_self]
    · rw [← h.flip i z,hi,neg_neg]
  rw [hs 0 x (he 0),hs 1 _ (by simpa using he 1),hs 2 _ (by simpa using he 2)]
  congr 1
  ext i
  fin_cases i <;> simp

theorem Homogeneous.layer (h : Homogeneous B) (hm : Modes B) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ A D : ℝ, ∀ x : Point 2, x 0^2 + x 1^2 = 1 - c → x 2^2 = c →
      B x = A + D * (x 0^2 * x 1^2) := by
  have hp : 0 < 1 - c := sub_pos.mpr hc'
  obtain ⟨a,b,hab⟩ := hm (√(1-c)) (√c) (Real.sqrt_pos.mpr hp)
  refine ⟨a+b,-8*b/(1-c)^2,fun x hx hz => ?_⟩
  let w : ℂ := ⟨x 0,x 1⟩
  have hn : ‖w‖ = √(1-c) := by
    rw [Complex.norm_def,Complex.normSq_mk,← pow_two,← pow_two,hx]
  have h0 : √(1-c) * Real.cos w.arg = x 0 := by rw [← hn]; exact Complex.norm_mul_cos_arg w
  have h1 : √(1-c) * Real.sin w.arg = x 1 := by rw [← hn]; exact Complex.norm_mul_sin_arg w
  have hq := Real.sq_sqrt hp.le
  rw [h.square (y := ![x 0,x 1,√c]) (by
    intro i
    fin_cases i <;> simp [Real.sq_sqrt hc,hz]),← h0,← h1,hab]
  have h4 : Real.cos (4*w.arg) = 1 - 8 * (Real.cos w.arg^2 * Real.sin w.arg^2) := by
    rw [show 4*w.arg = 2*(2*w.arg) by ring,Real.cos_two_mul,Real.cos_two_mul]
    nlinarith [Real.sin_sq w.arg]
  rw [h4,mul_pow,mul_pow,hq]
  field_simp
  ring

/-- On the unit sphere the kernel is a combination of three invariants. -/
theorem Homogeneous.sphere (h : Homogeneous B) (hm : Modes B) :
    ∃ c0 c1 c2 : ℝ, ∀ x : Point 2, x 0^2 + x 1^2 + x 2^2 = 1 →
      B x = c0 + c1 * pairs x + c2 * triple x := by
  have hl (c : ℝ) : ∃ A D : ℝ, 0 ≤ c → c < 1 →
      ∀ x : Point 2, x 0^2 + x 1^2 = 1 - c → x 2^2 = c → B x = A + D * (x 0^2 * x 1^2) := by
    by_cases hc : 0 ≤ c ∧ c < 1
    · obtain ⟨A,D,hA⟩ := h.layer hm hc.1 hc.2
      exact ⟨A,D,fun _ _ => hA⟩
    · exact ⟨0,0,fun h₁ h₂ => (hc ⟨h₁,h₂⟩).elim⟩
  choose A D hA using hl
  have hr (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c = 1) (h1 : c < 1) :
      B ![√a,√b,√c] = A c + D c * (a*b) := by
    rw [hA c hc h1 _ (by simp [Real.sq_sqrt ha,Real.sq_sqrt hb]; linarith)
      (by simp [Real.sq_sqrt hc])]
    simp [Real.sq_sqrt ha,Real.sq_sqrt hb]
  have hcyc (a b c : ℝ) : B ![√a,√b,√c] = B ![√b,√c,√a] := by
    rw [← h.perm (Equiv.addRight 1) ![√a,√b,√c]]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hAc (c : ℝ) (hc : 0 ≤ c) (h1 : c < 1) : A c = A 0 + D 0 * (c*(1-c)) := by
    have h₁ := hr 0 (1-c) c le_rfl (by linarith) hc (by ring) h1
    rw [hcyc,hr (1-c) c 0 (by linarith) hc le_rfl (by ring) one_pos] at h₁
    linarith
  have hDc (c : ℝ) (hc : 0 < c) (h1 : c ≤ 1/2) :
      D c = D 0 + (2*D (1/2) - 2*D 0) * c := by
    rcases h1.eq_or_lt with rfl|h1
    · ring
    have h₁ := hr (1/2) (1/2-c) c (by norm_num) (by linarith) hc.le (by ring) (by linarith)
    rw [hcyc,hr (1/2-c) c (1/2) (by linarith) hc.le (by norm_num) (by ring) (by norm_num),
      hAc c hc.le (by linarith),hAc (1/2) (by norm_num) (by norm_num)] at h₁
    have h₂ : (1/2-c) * (D c - (D 0 + (2*D (1/2) - 2*D 0) * c)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left (by linarith))
  have hf (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c = 1) (h1 : c ≤ 1/2) :
      B ![√a,√b,√c] = A 0 + D 0 * (a*b+b*c+c*a) + (2*D (1/2) - 2*D 0) * (a*b*c) := by
    rw [hr a b c ha hb hc hs (by linarith),hAc c hc (by linarith)]
    obtain rfl : a = 1-b-c := by linarith
    rcases hc.eq_or_lt with rfl|hc
    · ring
    rw [hDc c hc h1]
    ring
  refine ⟨A 0,D 0,2*D (1/2) - 2*D 0,fun x hx => ?_⟩
  rw [h.square (y := ![√(x 0^2),√(x 1^2),√(x 2^2)]) (by
    intro i
    fin_cases i <;> exact (Real.sq_sqrt (sq_nonneg _)).symm),pairs,triple]
  have p0 := sq_nonneg (x 0)
  have p1 := sq_nonneg (x 1)
  have p2 := sq_nonneg (x 2)
  by_cases h2 : x 2^2 ≤ 1/2
  · exact hf _ _ _ p0 p1 p2 hx h2
  rw [hcyc,hf _ _ _ p1 p2 p0 (by linarith) (by linarith)]
  ring

/-- The explicit form of the kernel away from the origin. -/
theorem Homogeneous.form (h : Homogeneous B) (hm : Modes B) :
    ∃ c0 c1 c2 : ℝ, ∀ x : Point 2, 0 < ∑ i, x i^2 →
      B x = c0 / √(∑ i, x i^2)^5 + c1 * pairs x / √(∑ i, x i^2)^9 +
        c2 * triple x / √(∑ i, x i^2)^11 := by
  obtain ⟨c0,c1,c2,hc⟩ := h.sphere hm
  refine ⟨c0,c1,c2,fun x hx => ?_⟩
  set r := √(∑ i, x i^2)
  have hr : 0 < r := Real.sqrt_pos.mpr hx
  have hq : r^2 = x 0^2 + x 1^2 + x 2^2 := by
    rw [Real.sq_sqrt hx.le,Fin.sum_univ_three]
  have hu : (r⁻¹ • x) 0^2 + (r⁻¹ • x) 1^2 + (r⁻¹ • x) 2^2 = 1 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
    rw [← mul_add,← mul_add,← hq,← mul_pow,inv_mul_cancel₀ hr.ne',one_pow]
  have h0 : r⁻¹ • x ≠ 0 :=
    smul_ne_zero (inv_ne_zero hr.ne') (by rintro rfl; simp at hx)
  rw [← smul_inv_smul₀ hr.ne' x,h.scale r hr _ h0,hc _ hu,smul_inv_smul₀ hr.ne' x]
  simp only [pairs,triple,Pi.smul_apply,smul_eq_mul]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
