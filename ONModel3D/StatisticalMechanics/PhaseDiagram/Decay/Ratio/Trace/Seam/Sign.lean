module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Stable
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Triangle

/-! The signs of the moments of a stable energy with background labels of net charge
minus one or minus two, plateau/seamfield.md (2) and traceaxis/pole.md (2). The
negative window may have any sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open Product
open StatisticalMechanics.LeeYang (Admits)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (reading rayleigh_causal)

variable {I : Type*} [Fintype I] {N : ℕ+} {i j : Fin N} {H : (I → Spin N) → ℝ}
  {hij : i ≠ j} {p q D : I → ℝ} {P M : List (I → ℝ)}

omit [Fintype I] in
theorem replicate_rays (i j : Fin N) (n : ℕ) (p : I → ℝ) (P M : List (I → ℝ)) :
    List.replicate n (ray i j 1 p) ++ rays i j P M = rays i j (List.replicate n p ++ P) M := by
  simp only [rays, List.map_append, List.map_replicate, List.append_assoc]

/-- The moment with `k` further positive and `n` further negative windows. -/
def grown (i j : Fin N) (H : (I → Spin N) → ℝ) (p D : I → ℝ) (P M : List (I → ℝ)) (k n : ℕ) : ℝ :=
  moment i j H (List.replicate k p ++ P : List _) (List.replicate n D ++ M : List _)

theorem source_eq (h : IsTurned hij H) (p D : I → ℝ) (P M : List (I → ℝ)) {k n : ℕ}
    (hc : k + P.length = n + M.length) :
    source H i (ray i j (-1) (-D)) (ray i j 1 p) (rays i j P M) k =
      (-1) ^ M.length * (grown i j H p D P M k n / n.factorial / k.factorial) := by
  rw [source, replicate_rays, h.reading_eq D (n := n) (by simpa using hc), grown]
  ring

theorem source_zero (h : IsTurned hij H) (p D : I → ℝ) (P M : List (I → ℝ))
    (hc : P.length < M.length) :
    source H i (ray i j (-1) (-D)) (ray i j 1 p) (rays i j P M) 0 = 0 := by
  rw [source, replicate_rays, h.reading_zero D (by simpa using hc), zero_div]

section
variable [Nonempty I] (ha : Admits i H) (h : IsTurned hij H) (hp : 0 ≤ p) (hP : ∀ f ∈ P, 0 ≤ f)
  (hM : ∀ f ∈ M, 0 ≤ f)
include ha h hp hP hM

/-- The two signs of net charge one. -/
theorem net_sign (hq : 0 ≤ q) (D : I → ℝ) (hc : M.length = P.length + 1) :
    let l := fun n => grown i j H p D P M (n + 1) n / (n + 1).factorial
    let t := fun n => grown i j H p D (q :: P) M n n / n.factorial
    l 2 * l 0 ≤ l 1 ^ 2 ∧
      t 0 * (t 2 * l 0 ^ 2 - 2 * t 1 * l 1 * l 0 - t 0 * l 2 * l 0 + 2 * t 0 * l 1 ^ 2) ≤ 0 := by
  intro l t
  have hs := source_causal (e := ray i j 1 p) (w := ray i j 1 q) (v := ray i j (-1) (-D)) ha
    (by simp [ray]) (ray_causal hij hp (by simp)) (ray_causal hij hq (by simp))
    (rays_causal hij hP hM)
  have he : ray i j 1 q :: rays i j P M = rays i j (q :: P) M := rfl
  rw [he] at hs
  set c := source H i (ray i j (-1) (-D)) (ray i j 1 p) (rays i j P M)
  set d := source H i (ray i j (-1) (-D)) (ray i j 1 p) (rays i j (q :: P) M)
  have hx : ((-1 : ℝ) ^ M.length) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  set ε := (-1 : ℝ) ^ M.length
  have h0 : c 0 = 0 := source_zero h p D P M (by omega)
  have h1 (n : ℕ) : c (n + 1) = ε * (l n / n.factorial) :=
    (source_eq h p D P M (k := n + 1) (n := n) (by omega)).trans (by simp only [l]; ring)
  have h2 (n : ℕ) : d n = ε * (t n / n.factorial) :=
    source_eq h p D (q :: P) M (k := n) (n := n) (by simp; omega)
  have c1 : c 1 = ε * l 0 := by simpa using h1 0
  have c2 : c 2 = ε * l 1 := by simpa using h1 1
  have c3 : c 3 = ε * (l 2 / 2) := by simpa using h1 2
  have d0 : d 0 = ε * t 0 := by simpa using h2 0
  have d1 : d 1 = ε * t 1 := by simpa using h2 1
  have d2 : d 2 = ε * (t 2 / 2) := by simpa using h2 2
  obtain ⟨s1, s2⟩ := hs
  simp only [square, hankel, h0, c1, c2, c3, d0, d1, d2] at s1 s2
  constructor
  · have : ε ^ 2 * (l 1 ^ 2 - l 2 * l 0) = (ε * l 1) ^ 2 - 2 * (ε * l 0) * (ε * (l 2 / 2)) +
        2 * 0 * c 4 := by ring
    rw [← this, hx, one_mul, sub_nonneg] at s1
    exact s1
  · refine nonpos_of_mul_nonneg_right (a := -(ε ^ 2) ^ 2 / 2) (s2.trans_eq ?_) (by rw [hx]; norm_num)
    ring

/-- The two signs of net charge two. -/
theorem pair_sign (q : I → ℝ) (hc : M.length = P.length + 2) :
    moment i j H (p :: p :: P : List _) M * moment i j H (q :: q :: P : List _) M ≤
      moment i j H (p :: q :: P : List _) M ^ 2 := by
  have key (w : I → ℝ) : moment i j H (p :: p :: P : List _) M * moment i j H (w :: w :: P : List _) M ≤
      2 * moment i j H (w :: p :: P : List _) M ^ 2 := by
    have hq (Q : List (I → ℝ)) (k : List (LeeYang.Axis I N → ℝ)) (n : ℕ)
        (hk : k.Perm (rays i j M Q)) (hn : M.length = n + Q.length) :
        reading H i [] (ray i j (-1) (-w)) k = (-1) ^ Q.length *
          moment i j H (List.replicate n w ++ Q : List _) M / n.factorial := by
      rw [← moment_symm, ← h.reading_eq w hn, reading, reading, tags_perm i hk]
    have hm (f : I → ℝ) (Q : List (I → ℝ)) :
        (ray i j (-1) f :: rays i j M Q).Perm (rays i j M (f :: Q)) := List.perm_middle.symm
    have hr := rayleigh_causal (l := []) (k := rays i j M P) (v := ray i j (-1) (-w)) ha
      (by simp [ray]) (ray_causal hij hp (s := -1) (by simp)) (ray_causal hij hp (s := -1) (by simp))
      (by simp) (rays_causal hij hM hP)
    have hx : ((-1 : ℝ) ^ P.length) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have r0 : reading H i [] (ray i j (-1) (-w)) (rays i j M P) = (-1) ^ P.length *
        (moment i j H (w :: w :: P : List _) M / 2) :=
      (hq P _ 2 (.refl _) (by omega)).trans (by rw [mul_div_assoc]; norm_num [Nat.factorial])
    have r1 : reading H i [] (ray i j (-1) (-w)) (ray i j (-1) p :: rays i j M P) =
        (-1) ^ P.length * -moment i j H (w :: p :: P : List _) M :=
      (hq (p :: P) _ 1 (hm p P) (by simp; omega)).trans (by
        rw [List.length_cons, pow_succ, Nat.factorial_one, Nat.cast_one, div_one]
        change _ * -1 * moment i j H (w :: p :: P : List _) M = _
        ring)
    have r2 : reading H i [] (ray i j (-1) (-w))
        (ray i j (-1) p :: ray i j (-1) p :: rays i j M P) =
        (-1) ^ P.length * moment i j H (p :: p :: P : List _) M :=
      (hq (p :: p :: P) _ 0 (((hm p P).cons _).trans (hm p (p :: P))) (by simp; omega)).trans (by
        rw [List.length_cons, List.length_cons, pow_succ, pow_succ, Nat.factorial_zero,
          Nat.cast_one, div_one]
        change _ * -1 * -1 * moment i j H (p :: p :: P : List _) M = _
        ring)
    rw [r0, r1, r2] at hr
    nlinarith only [hr, hx, mul_mul_mul_comm ((-1 : ℝ) ^ P.length)
      (moment i j H (p :: p :: P : List _) M) ((-1 : ℝ) ^ P.length)
      (moment i j H (w :: w :: P : List _) M / 2)]
  have hs (a b : I → ℝ) : moment i j H (a :: b :: P : List _) M =
      moment i j H (b :: a :: P : List _) M := by
    rw [Multiset.coe_eq_coe.mpr (List.Perm.swap b a P)]
  have ht (r : ℝ) (b : I → ℝ) : moment i j H ((q + r • p) :: b :: P : List _) M =
      moment i j H (q :: b :: P : List _) M + r * moment i j H (p :: b :: P : List _) M := by
    simp only [← Multiset.cons_coe]
    rw [moment_add h.continuous, moment_smul]
  set A := moment i j H (p :: p :: P : List _) M
  set B := moment i j H (p :: q :: P : List _) M
  set C := moment i j H (q :: q :: P : List _) M
  by_cases h0 : A = 0
  · rw [h0, zero_mul]
    exact sq_nonneg _
  have hk := key (q + (-(B / A)) • p)
  rw [ht, ht, hs q (q + _), hs p (q + _), ht, ht, hs q p] at hk
  have e1 : A * (C + -(B / A) * B + -(B / A) * (B + -(B / A) * A)) = A * C - B ^ 2 := by
    field_simp
    ring
  have e2 : B + -(B / A) * A = 0 := by field_simp; ring
  rw [e1, e2] at hk
  linarith only [hk]

end

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
