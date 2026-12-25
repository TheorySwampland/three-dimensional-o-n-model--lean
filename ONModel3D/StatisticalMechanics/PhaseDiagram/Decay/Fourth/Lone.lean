module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Plane

/-! One window separated from the other three, summable/double.md (4): the
averages with one star on each side vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory Filter InnerProductSpace
open Infrared (scalarLaplace)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open scoped Laplacian

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ}

theorem shell_mild (I : Input β i j ν) (hd : Divergent (deficit i j ν)) :
    Mild (deficit i j ν) (shell i j ν) :=
  .of_summable hd I.energy.abs

/-- A sequence below the square root of an energy and a controlled cost. -/
theorem average_zero (I : Input β i j ν) (hd : Divergent (deficit i j ν))
    (hΛ : IsAverage (deficit i j ν) Λ) (M : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) {s : ℕ → ℝ}
    (hs : ∀ᶠ k in atTop, |s k| ≤ Q * (Real.sqrt (shell i j ν (k-M)) *
      Real.sqrt (shell i j ν (k-M) + deficit i j ν (k+M)))) : Λ s = 0 := by
  let e : ℕ → ℝ := fun k => |shell i j ν (k-M)|
  have he : Mild (deficit i j ν) e := ((shell_mild I hd).earlier hd M).mono fun k => (abs_abs _).le
  have hz : Λ e = 0 := by
    have h1 := hΛ.back hd ((shell_mild I hd).mono (s := fun k => |shell i j ν k|)
      fun k => (abs_abs _).le) M
    exact h1.trans (hΛ.summable _ (by simpa only [abs_abs] using I.energy.abs))
  let t : ℕ → ℝ := e + fun k => deficit i j ν (k+M)
  have ht : Mild (deficit i j ν) t := he.add ((Mild.self hd).laterN hd M)
  have hdn (k : ℕ) := deficit_nonneg I.positive k
  have en (k : ℕ) : 0 ≤ e k := abs_nonneg _
  have tn (k : ℕ) : 0 ≤ t k := add_nonneg (abs_nonneg _) (hdn _)
  have hm : Mild (deficit i j ν) (Q⁻¹ • s) := by
    refine .of_eventually hd (he.add ht) (hs.mono fun k hk => ?_)
    have hn : 0 ≤ e k + t k := add_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (hdn _))
    rw [Pi.add_apply,abs_of_nonneg hn,Pi.smul_apply,smul_eq_mul,abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hQ)]
    rcases hQ.eq_or_lt with rfl | hQ
    · simpa using hn
    rw [inv_mul_le_iff₀ hQ]
    refine hk.trans (mul_le_mul_of_nonneg_left ?_ hQ.le)
    refine (mul_le_mul (Real.sqrt_le_sqrt (le_abs_self _)) (Real.sqrt_le_sqrt
      (add_le_add_left (le_abs_self _) _)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    have h2 := two_mul_le_add_sq (Real.sqrt (e k)) (Real.sqrt (t k))
    rw [Real.sq_sqrt (en k),Real.sq_sqrt (tn k)] at h2
    have h3 := mul_nonneg (Real.sqrt_nonneg (e k)) (Real.sqrt_nonneg (t k))
    change Real.sqrt (e k) * Real.sqrt (t k) ≤ _
    linarith
  rcases hQ.eq_or_lt with rfl | hQ
  · rw [← map_zero Λ]
    refine hΛ.congr (hs.mono fun k hk => ?_)
    rw [zero_mul] at hk
    exact abs_nonpos_iff.mp hk
  have := hΛ.cauchy hm he ht (fun k => abs_nonneg _) (fun k => add_nonneg (abs_nonneg _) (hdn _))
    (hs.mono fun k hk => ?_)
  · rw [hz,Real.sqrt_zero,zero_mul,map_smul,smul_eq_mul,abs_nonpos_iff] at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hQ.ne')
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hQ),inv_mul_le_iff₀ hQ]
    exact hk.trans (mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt (le_abs_self _))
      (Real.sqrt_le_sqrt (add_le_add_left (le_abs_self _) _)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) hQ.le)

theorem lone (I : Input β i j ν) (hd : Divergent (deficit i j ν))
    (hΛ : IsAverage (deficit i j ν) Λ) : Lone (averaged i j I.symmetric Λ) := by
  intro v a b hv hab p q h l sp sq wh wl hp hq hh hl
  obtain ⟨n1,C1,c1,p1,p2,p3,-⟩ := sp.uniform_stencil
  obtain ⟨n2,C2,c2,q1,q2,q3,-⟩ := sq.uniform_stencil
  obtain ⟨n3,C3,c3,h1,l1,-,-⟩ := exists_common wh wl wh wl
  let n₀ := n1+n2+n3
  let B := C1+C2+C3+1
  have hB : 0 < B := by positivity
  have m1 : n1 ≤ n₀ := by omega
  have m2 : n2 ≤ n₀ := by omega
  have m3 : n3 ≤ n₀ := by omega
  have lift {u : Space → ℝ} {c : ℝ} {r : ℕ} (hr : r ≤ n₀) (hc : c ≤ B)
      (hu : ∀ x, |u x| ≤ c * unitCube r x) (x : Space) : |u x| ≤ B * unitCube n₀ x :=
    (hu x).trans (mul_le_mul hc (unitCube_mono hr x) (unitCube_nonneg _ _) hB.le)
  have p1' := lift m1 (by linarith) p1
  have q1' := lift m2 (by linarith) q1
  have h1' := lift m3 (by linarith) h1
  have l1' := lift m3 (by linarith) l1
  have p3' := p3.mono m1 (show C1 ≤ B by linarith) hB.le
  have q3' := q3.mono m2 (show C2 ≤ B by linarith) hB.le
  obtain ⟨n,hn,M,hM,hpl⟩ := exists_plane hv hab n₀
  obtain ⟨Q,hQ,hcr⟩ := cross_bound I M hB
  have key : ∀ᶠ k in atTop,
      |scaled i j I.symmetric k (stencil k p) (stencil k q) h l| ≤
        Q * (Real.sqrt (shell i j ν (k-M)) *
          Real.sqrt (shell i j ν (k-M) + deficit i j ν (k+M))) ∧
      |scaled i j I.symmetric k (stencil k p) h (stencil k q) l| ≤
        Q * (Real.sqrt (shell i j ν (k-M)) *
          Real.sqrt (shell i j ν (k-M) + deficit i j ν (k+M))) := by
    filter_upwards [eventually_ge_atTop (M+2),sample_stencil sp,sample_stencil sq,p3',q3']
      with k hk ep eq bp bq
    obtain ⟨m,hm,hsep⟩ := hpl k (by omega)
    have h0 : n₀ ≤ k := by omega
    have t2 : (2:ℤ) ≤ 2^(k-M) := by
      calc (2:ℤ) = 2^1 := rfl
        _ ≤ 2^(k-M) := pow_le_pow_right₀ (by norm_num) (by omega)
    have t0 : (0:ℤ) ≤ 2^(k-M) := by positivity
    have iP := inside_sample (n := n) hB.le h0 hM hm p1'
    have iQ := inside_sample (n := n) hB.le h0 hM hm q1'
    have iH := inside_sample (n := n) hB.le h0 hM hm h1'
    have iL := inside_sample (n := n) hB.le h0 hM hm l1'
    have iS := inside_sample (n := n) hB.le h0 hM hm bq
    have sup {A : Site → Prop} {c : ℝ} {u : Site →₀ ℝ} (hu : ∀ x ∈ u.support, A x) :
        ∀ x ∈ (c•u).support, A x := fun x hx => hu x (Finsupp.support_smul hx)
    -- the sides of the four windows
    have sides : (Below n (m-2^(k-M)) (sample k p) ∨ Above n (m+2^(k-M)) (sample k p)) ∧
        (Below n (m-2^(k-M)) (sample k q) ∨ Above n (m+2^(k-M)) (sample k q)) ∧
        ((Above n m (sample k (stencil k p)) ∧ Below n m (sample k (stencil k q)) ∧
          Below n m (sample k h) ∧ Below n m (sample k l)) ∨
        (Below n m (sample k (stencil k p)) ∧ Above n m (sample k (stencil k q)) ∧
          Above n m (sample k h) ∧ Above n m (sample k l))) := by
      rw [ep,eq]
      rcases hsep with ⟨hU,hL⟩ | ⟨hU,hL⟩
      · have sP : Above n (m+2^(k-M)) (sample k p) := fun x hx => hU x (hp _ (sample_support hx))
        have sQ : Below n (m-2^(k-M)) (sample k q) := fun x hx => hL x (hq _ (sample_support hx))
        exact ⟨.inr sP,.inl sQ,.inl ⟨sup (sP.laplace t2),sup (sQ.laplace t2),
          fun x hx => (hL x (hh _ (sample_support hx))).trans (by linarith),
          fun x hx => (hL x (hl _ (sample_support hx))).trans (by linarith)⟩⟩
      · have sP : Below n (m-2^(k-M)) (sample k p) := fun x hx => hU x (hp _ (sample_support hx))
        have sQ : Above n (m+2^(k-M)) (sample k q) := fun x hx => hL x (hq _ (sample_support hx))
        exact ⟨.inl sP,.inr sQ,.inr ⟨sup (sP.laplace t2),sup (sQ.laplace t2),
          fun x hx => (hL x (hh _ (sample_support hx))).trans' (by linarith),
          fun x hx => (hL x (hl _ (sample_support hx))).trans' (by linarith)⟩⟩
    obtain ⟨dP,dQ,hs⟩ := sides
    have sP : Starred i j ν n m k M B (sample k (stencil k p)) := by
      rw [ep]; exact star_cost I hn hB (by omega) iP dP
    have sQ : Starred i j ν n m k M B (sample k (stencil k q)) := by
      rw [eq]; exact star_cost I hn hB (by omega) iQ dQ
    have hs1 := hcr k hk n m _ (sample k h) (sample k (stencil k q)) (sample k l)
      (hs.imp (fun ⟨x1,x2,x3,x4⟩ => ⟨x1,x3,x2,x4⟩) fun ⟨x1,x2,x3,x4⟩ => ⟨x1,x3,x2,x4⟩)
      sP iH iS iL (.inr (.inl sQ))
    have hs2 := hcr k hk n m _ (sample k l) (sample k (stencil k q)) (sample k h)
      (hs.imp (fun ⟨x1,x2,x3,x4⟩ => ⟨x1,x4,x2,x3⟩) fun ⟨x1,x2,x3,x4⟩ => ⟨x1,x4,x2,x3⟩)
      sP iL iS iH (.inr (.inl sQ))
    have hs3 := hcr k hk n m _ (sample k (stencil k q)) (sample k h) (sample k l) hs
      sP iS iH iL (.inl sQ)
    have hs4 := hcr k hk n m _ (sample k l) (sample k h) (sample k (stencil k q))
      (hs.imp (fun ⟨x1,x2,x3,x4⟩ => ⟨x1,x4,x3,x2⟩) fun ⟨x1,x2,x3,x4⟩ => ⟨x1,x4,x3,x2⟩)
      sP iL iH iS (.inr (.inr sQ))
    have fin (x y : ℝ) {T : ℝ} (hx : |x| ≤ Q * 1024^k * T) (hy : |y| ≤ Q * 1024^k * T) :
        |(x + y)/2/1024^k| ≤ Q * T := by
      rw [abs_div,abs_div,abs_two,abs_of_pos (by positivity : (0:ℝ) < 1024^k),
        div_le_iff₀ (by positivity)]
      linarith [abs_add_le x y]
    exact ⟨fin _ _ hs1 hs2,fin _ _ hs3 hs4⟩
  have uh := Uniform.const h1'
  have ul := Uniform.const l1'
  have uq := Uniform.const (lift m2 (by linarith) q2)
  constructor
  · rw [averaged_apply]
    refine (replace I.symmetric I.positive hd hΛ sp hB.le uq uh ul).trans ?_
    have e1 : (Λ fun k => scaled i j I.symmetric k (stencil k p) (Δ q) h l) =
        Λ fun k => scaled i j I.symmetric k (Δ q) (stencil k p) h l :=
      congrArg Λ (funext fun k => (scaled_positive I.symmetric I.positive k).swap _ _ _ _)
    rw [e1]
    refine (replace I.symmetric I.positive hd hΛ sq hB.le p3' uh ul).trans ?_
    refine average_zero I hd hΛ M hQ (key.mono fun k hk => ?_)
    rw [(scaled_positive I.symmetric I.positive k).swap]
    exact hk.1
  · rw [averaged_apply]
    refine (replace I.symmetric I.positive hd hΛ sp hB.le uh uq ul).trans ?_
    have e1 : (Λ fun k => scaled i j I.symmetric k (stencil k p) h (Δ q) l) =
        Λ fun k => scaled i j I.symmetric k (Δ q) l (stencil k p) h :=
      congrArg Λ (funext fun k => (scaled_positive I.symmetric I.positive k).pair _ _ _ _)
    rw [e1]
    refine (replace I.symmetric I.positive hd hΛ sq hB.le ul p3' uh).trans ?_
    refine average_zero I hd hΛ M hQ (key.mono fun k hk => ?_)
    rw [(scaled_positive I.symmetric I.positive k).pair]
    exact hk.2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
