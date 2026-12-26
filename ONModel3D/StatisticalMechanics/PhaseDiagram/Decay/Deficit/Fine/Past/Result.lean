module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Row

/-! Fine frequencies in the full box, including the unmarked and single-label cases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant

variable {r k q n R g : ℕ} {D U : Finset (Fin r)} {o : Site} {d : Fin r → ℕ}
  {H : Fin r → Site → Site → ℝ} {b β ρ : ℝ} {p : ℤ} {x z : Fin r → Site}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem choose_scale {X : ℝ} (hX : 1 ≤ X) (hr : 1 ≤ r) {m : ℕ} (hm : 1 ≤ m)
    (hq : (26+q)*q ≤ m) {C : ℝ} (hC : 2*(m:ℝ) ≤ C) :
    ∃ n : ℕ, m ≤ n ∧ (26+q)*r*q ≤ n ∧ X ≤ n ∧ (n:ℝ) ≤ C*r*X := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ := one_le_mul_of_one_le_of_one_le hm' hr'
  have h₂ := one_le_mul_of_one_le_of_one_le h₁ hX
  let n := ⌈(m:ℝ)*r*X⌉₊
  have hl : (m:ℝ)*r ≤ n := (le_mul_of_one_le_right (by positivity) hX).trans (Nat.le_ceil _)
  have hl' : m*r ≤ n := by exact_mod_cast hl
  refine ⟨n,(Nat.le_mul_of_pos_right _ hr).trans hl',?_,
    (le_mul_of_one_le_left (by linarith) h₁).trans (Nat.le_ceil _),?_⟩
  · rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ hq).trans hl'
  exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ (m:ℝ)*r*X)).le.trans
    ((show (m:ℝ)*r*X+1 ≤ 2*(m:ℝ)*r*X by linarith).trans (by gcongr))

theorem constant {X C : ℝ} (hX : 1 ≤ X) (hr : 1 ≤ r) (hc : 1 + 27 * max 1 b ≤ C)
    (hn : (n:ℝ) ≤ C*r*X) :
    (1+27*max 1 b)^r * (n:ℝ)^(total q*r) ≤ (C*r*X)^(((total q:ℝ)+1)*r) := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have h₀ : 1 ≤ C := by linarith [le_max_left 1 b]
  have h₁ : C ≤ C*r*X :=
    (le_mul_of_one_le_right (by linarith) hr').trans (le_mul_of_one_le_right (by positivity) hX)
  rw [show ((total q:ℝ)+1)*r = ((r+total q*r:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast,pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hc.trans h₁) _)
    (pow_le_pow_left₀ (by positivity) hn _) (by positivity) (by positivity)

theorem fine_point (h : Setting β ν i j) : Terminal.FinePoint i j ν := by
  refine ⟨1/32000000,by norm_num,1,1/10000,by norm_num,fun η hη hη' C₀ b k hk q hq => ?_⟩
  obtain ⟨n₀,hn₀,hp⟩ := point_norm h (by linarith : 1 ≤ 1+η) (by linarith) C₀ q hq
  let m := max n₀ ((26+q)*q)
  let C := max (2*(m:ℝ)) (1+27*max 1 b)
  have hm : 1 ≤ m := by unfold m; omega
  have hC : 1 ≤ C := by unfold C; linarith [le_max_right (2*(m:ℝ)) (1+27*max 1 b),le_max_left 1 b]
  refine ⟨total q+1,C,hC,1,fun R hR hrec g hg hl p o r hr D d H hd hu => ?_⟩
  have hx : 1 ≤ (R:ℝ)/g := (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hl)
  obtain ⟨n,hn,hq',hX,hc⟩ := choose_scale hx hr hm (le_max_right _ _) (le_max_left _ _ :
    2*(m:ℝ) ≤ C)
  have hs : Stencil o D d k b H := ⟨hk,fun a ha => (hd a ha).1,hu⟩
  refine (hp n ((le_max_left _ _).trans hn) R hR hrec g hg hl hX p r hr hq' D d o k b H hs
    (fun a ha => (hd a ha).2)).trans ?_
  rw [← rate_eq D (Nat.cast_nonneg R),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (constant hx hr (le_max_right _ _) hc)
    (rate_nonneg (Nat.cast_nonneg R))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
