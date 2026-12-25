module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Difference
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Linear

/-! In the averages the Laplacian of a smooth window may be replaced by the
rescaled lattice Laplacian, summable/double.md. The other windows may depend on
the scale as long as they stay in a fixed box with a fixed height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory Filter InnerProductSpace
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open scoped Laplacian

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ} {p : Space → ℝ} {g h l : ℕ → Space → ℝ}

/-- Windows of all scales in one box with one height. -/
def Uniform (n : ℕ) (C : ℝ) (g : ℕ → Space → ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ x, |g k x| ≤ C * unitCube n x

theorem Uniform.mono {m n : ℕ} {B C : ℝ} (hg : Uniform m B g) (hm : m ≤ n) (hB : B ≤ C)
    (h0 : 0 ≤ C) : Uniform n C g :=
  Filter.Eventually.mono hg fun _ hk x => (hk x).trans
    (mul_le_mul hB (unitCube_mono hm x) (unitCube_nonneg _ _) h0)

theorem Uniform.const {n : ℕ} {C : ℝ} {f : Space → ℝ} (hf : ∀ x, |f x| ≤ C * unitCube n x) :
    Uniform n C fun _ => f := .of_forall fun _ => hf

theorem exists_window_radius {K : ℝ} : ∃ n : ℕ, ∀ x : Space, ‖x‖ ≤ K → unitCube n x = 1 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt K (one_lt_two (α := ℝ))
  exact ⟨n,fun x hx => ite_eq_left fun l => (PiLp.norm_apply_le x l).trans (hx.trans hn.le)⟩

theorem Smooth.uniform_stencil (hp : Smooth p) :
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (∀ x, |p x| ≤ C * unitCube n x) ∧
      (∀ x, |(Δ p) x| ≤ C * unitCube n x) ∧ Uniform n C (fun k => stencil k p) ∧
      ∀ ε > 0, Uniform n ε fun k => (Δ p) - stencil k p := by
  obtain ⟨n1,C1,h1,l1⟩ := hp.window.le_cube
  obtain ⟨n2,C2,h2,l2⟩ := hp.laplacian.window.le_cube
  obtain ⟨K,hK⟩ := hp.window.support
  obtain ⟨L,hL⟩ := hp.laplacian.window.support
  obtain ⟨n3,h3⟩ := exists_window_radius (K := max (K+1) L)
  have hd (ε : ℝ) (hε : 0 < ε) : Uniform n3 ε fun k => (Δ p) - stencil k p := by
    refine (hp.stencil_tendsto hε).mono fun k hk x => ?_
    change |(Δ p) x - stencil k p x| ≤ _
    by_cases hx : ‖x‖ ≤ max (K+1) L
    · rw [h3 x hx,mul_one,abs_sub_comm]
      exact hk x
    · have e1 : (Δ p) x = 0 := by_contra fun h0 => hx ((hL x h0).trans (le_max_right _ _))
      have e2 : stencil k p x = 0 := by_contra fun h0 =>
        hx ((stencil_support hK k x h0).trans (le_max_left _ _))
      rw [e1,e2,sub_zero,abs_zero]
      exact mul_nonneg hε.le (unitCube_nonneg _ _)
  let n := n1 + n2 + n3
  have m1 : n1 ≤ n := by omega
  have m2 : n2 ≤ n := by omega
  have m3 : n3 ≤ n := by omega
  refine ⟨n,C1+C2+1,by linarith,fun x => ?_,fun x => ?_,?_,fun ε hε =>
    (hd ε hε).mono m3 le_rfl hε.le⟩
  · exact (l1 x).trans (mul_le_mul (by linarith) (unitCube_mono m1 x) (unitCube_nonneg _ _)
      (by linarith))
  · exact (l2 x).trans (mul_le_mul (by linarith) (unitCube_mono m2 x) (unitCube_nonneg _ _)
      (by linarith))
  · refine Filter.Eventually.mono (hd 1 one_pos) fun k hk x => ?_
    have e : stencil k p x = (Δ p) x - ((Δ p) - stencil k p) x := by rw [Pi.sub_apply]; ring
    beta_reduce
    rw [e]
    have b1 := (l2 x).trans (mul_le_mul_of_nonneg_left (unitCube_mono m2 x) h2)
    have b2 := (hk x).trans (mul_le_mul_of_nonneg_left (unitCube_mono m3 x) zero_le_one)
    have b3 := mul_nonneg h1 (unitCube_nonneg n x)
    refine (abs_sub _ _).trans ?_
    linarith

theorem scaled_uniform (hs : IsSpinSymmetric ν)
    (hp : ∀ f h k : Site →₀ ℝ, 0 ≤ h → 0 ≤ k → 0 ≤ form i j ν f f h k)
    {f : ℕ → Space → ℝ} {n : ℕ} {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hf : Uniform n a f)
    (hg : Uniform n C g) (hh : Uniform n C h) (hl : Uniform n C l) :
    ∀ᶠ k in atTop, |scaled i j hs k (f k) (g k) (h k) (l k)| ≤
      a * (C*C*C*1024^n) * deficit i j ν (k+n) := by
  filter_upwards [eventually_ge_atTop n,hf,hg,hh,hl] with k hk l1 l2 l3 l4
  exact (scaled_le hs hp hk ha hC hC hC l1 l2 l3 l4).trans_eq (by ring)

/-- Replacement of the first window. -/
theorem replace (hs : IsSpinSymmetric ν)
    (hp : ∀ f h k : Site →₀ ℝ, 0 ≤ h → 0 ≤ k → 0 ≤ form i j ν f f h k)
    (hd : Divergent (deficit i j ν)) (hΛ : IsAverage (deficit i j ν) Λ) (hq : Smooth p)
    {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (hg : Uniform n C g) (hh : Uniform n C h)
    (hl : Uniform n C l) :
    (Λ fun k => scaled i j hs k (Δ p) (g k) (h k) (l k)) =
      Λ fun k => scaled i j hs k (stencil k p) (g k) (h k) (l k) := by
  obtain ⟨m,B,hB,-,-,-,hu⟩ := hq.uniform_stencil
  rw [← sub_eq_zero,← map_sub]
  refine hΛ.small hd (((Mild.self hd).laterN hd (m+n)).smul (C*C*C*1024^(m+n))) fun ε hε => ?_
  have hm : n ≤ m+n := Nat.le_add_left _ _
  refine (scaled_uniform hs hp hε.le hC ((hu ε hε).mono (Nat.le_add_right m n) le_rfl hε.le)
    (hg.mono hm le_rfl hC) (hh.mono hm le_rfl hC) (hl.mono hm le_rfl hC)).mono fun k hk => ?_
  have e : scaled i j hs k ((Δ p) - stencil k p) (g k) (h k) (l k) =
      scaled i j hs k (Δ p) (g k) (h k) (l k) -
        scaled i j hs k (stencil k p) (g k) (h k) (l k) := form_sub_first _ _ _ _ _ _
  refine (e ▸ hk).trans_eq ?_
  rw [Pi.smul_apply,smul_eq_mul,abs_of_nonneg (mul_nonneg (by positivity)
    (deficit_nonneg hp _)),mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
