module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Part

/-! The table of split pairs of a hidden sign, as a solution of an integral
equation in the hidden coordinates, and the two integrations by parts of
uniform-phase-diagram/center/sign.md, (3) and (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside ev_add ev_sub ev_mul ev_sum ev_C ev_X visible_X
  visible_pderiv)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The table `mass * M` of center/sign.md, (3), for the hidden couplings `A` and
the weights `c`. Under the Laplace transform in the squared hidden coordinates
the equation says that a path from `i` is a matrix element of the resolvent. -/
structure Table (A : I → I → ℝ) (c : I → ℝ) where
  entry : I → I → (I → ℝ) → ℝ
  continuous_entry : ∀ i j, Continuous (entry i j)
  equation : ∀ i j (x : I → ℝ), (∀ l, |x l| ≤ 1) → entry i j x = x i * ∫ s in (0:ℝ)..x i,
    (∑ m, A i m * entry m j (Function.update x i s) + c i * first A c j (Function.update x i s))
  symm : ∀ i j (x : I → ℝ), (∀ l, |x l| ≤ 1) → entry i j x = entry j i x
  nonneg : ∀ i j (x : I → ℝ), (∀ l, |x l| ≤ 1) → 0 ≤ entry i j x
  gram : ∀ (x v : I → ℝ), (∀ l, |x l| ≤ 1) →
    mass A x * ∑ i, ∑ j, v i * v j * entry i j x ≤ (∑ i, v i * first A c i x) ^ 2

variable {N : ℕ+} {a : Fin N} {V : Poly I N} {A : I → I → ℝ} {c : I → ℝ}

theorem Table.flow (M : Table A c) (hV : V ∈ visible I a a) (i j : I) :
    Flow a V i (M.entry i j) fun x => ∑ m, A i m * M.entry m j x + c i * first A c j x :=
  flow_of_climb hV i (M.continuous_entry i j) ((continuous_finsetSum _ fun m _ =>
    continuous_const.mul (M.continuous_entry m j)).add (continuous_const.mul (continuous_first j)))
      (M.equation i j)

/-- The weighted radial part `H` of a table of vectors. -/
def height (a : Fin N) (c : I → ℝ) (w : I → Fin N → Poly I N) : Poly I N :=
  ∑ i, ∑ k ∈ outside a a, C (c i) * (X (i, k) * w i k)

/-- The divergence `g` of a table of vectors with the visible action. -/
def gain (a : Fin N) (A : I → I → ℝ) (V : Poly I N) (w : I → Fin N → Poly I N) (j : I) :
    Poly I N :=
  ∑ l ∈ outside a a, (pderiv (j, l) (w j l) + w j l * pderiv (j, l) V) -
    ∑ m, C (A j m) * ∑ l ∈ outside a a, X (m, l) * w m l

omit [DecidableEq I] in
theorem height_visible {w : I → Fin N → Poly I N} (hw : ∀ i k, w i k ∈ visible I a a) :
    height a c w ∈ visible I a a :=
  sum_mem fun i _ => sum_mem fun _ hk => mul_mem ((visible I a a).algebraMap_mem _)
    (mul_mem (visible_X (mem_outside.mp hk).1 (mem_outside.mp hk).1 i) (hw _ _))

omit [DecidableEq I] in
theorem gain_visible (hV : V ∈ visible I a a) {w : I → Fin N → Poly I N}
    (hw : ∀ i k, w i k ∈ visible I a a) (j : I) : gain a A V w j ∈ visible I a a :=
  sub_mem (sum_mem fun _ _ => add_mem (visible_pderiv (hw _ _) _)
    (mul_mem (hw _ _) (visible_pderiv hV _)))
    (sum_mem fun m _ => mul_mem ((visible I a a).algebraMap_mem _) (sum_mem fun _ hk =>
      mul_mem (visible_X (mem_outside.mp hk).1 (mem_outside.mp hk).1 m) (hw _ _)))

omit [DecidableEq I] in
theorem reading_linear {f : I → (I → ℝ) → ℝ} {h : (I → ℝ) → ℝ} (hf : ∀ i, Continuous (f i))
    (hh : Continuous h) (r : I → ℝ) (s : ℝ) (p : Poly I N) :
    reading a V (fun x => ∑ m, r m * f m x + s * h x) p =
      ∑ m, r m * reading a V (f m) p + s * reading a V h p := by
  have h1 (m : I) : Continuous fun x => r m * f m x := continuous_const.mul (hf m)
  have h2 : Continuous fun x => ∑ m, r m * f m x := continuous_finsetSum _ fun m _ => h1 m
  have h3 : Continuous fun x => s * h x := continuous_const.mul hh
  rw [reading_add_left h2 h3, reading_sum_left _ h1, reading_const_mul_left]
  simp only [reading_const_mul_left]

omit [DecidableEq I] in
/-- Both identities of (4) at once. -/
theorem part (hs : ∀ i j, A i j = A j i) {f : I → (I → ℝ) → ℝ} {h : (I → ℝ) → ℝ}
    (hf : ∀ i, Continuous (f i)) (hh : Continuous h)
    (hF : ∀ i, Flow a V i (f i) fun x => ∑ m, A i m * f m x + c i * h x)
    {w : I → Fin N → Poly I N} (hw : ∀ i k, w i k ∈ visible I a a) {p : Poly I N}
    (hp : p ∈ visible I a a) :
    ∑ i, ∑ k ∈ outside a a, reading a V (f i) (w i k * pderiv (i, k) p) =
      reading a V h (p * height a c w) - ∑ j, reading a V (f j) (p * gain a A V w j) := by
  have h1 (i : I) (k : Fin N) (hk : k ∈ outside a a) :
      reading a V (f i) (w i k * pderiv (i, k) p) =
        ∑ m, A i m * reading a V (f m) (p * (X (i, k) * w i k)) +
          c i * reading a V h (p * (X (i, k) * w i k)) -
            reading a V (f i) (p * (pderiv (i, k) (w i k) + w i k * pderiv (i, k) V)) := by
    have h2 := hF i k (mem_outside.mp hk).1 (p * w i k) (mul_mem hp (hw i k))
    have h3 : pderiv (i, k) (p * w i k) + p * w i k * pderiv (i, k) V =
        w i k * pderiv (i, k) p + p * (pderiv (i, k) (w i k) + w i k * pderiv (i, k) V) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    have h4 : X (i, k) * (p * w i k) = p * (X (i, k) * w i k) := by ring
    rw [h3, h4, reading_add (hf i), reading_linear hf hh] at h2
    linarith only [h2]
  have h5 : reading a V h (p * height a c w) =
      ∑ i, ∑ k ∈ outside a a, c i * reading a V h (p * (X (i, k) * w i k)) := by
    rw [height, Finset.mul_sum, reading_sum _ hh]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, reading_sum _ hh]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_left_comm, reading_const_mul]
  have h6 (j : I) : reading a V (f j) (p * gain a A V w j) =
      ∑ k ∈ outside a a, reading a V (f j) (p * (pderiv (j, k) (w j k) + w j k * pderiv (j, k) V)) -
        ∑ i, ∑ k ∈ outside a a, A i j * reading a V (f j) (p * (X (i, k) * w i k)) := by
    have e : p * gain a A V w j =
        ∑ k ∈ outside a a, p * (pderiv (j, k) (w j k) + w j k * pderiv (j, k) V) +
          C (-1) * ∑ i, ∑ k ∈ outside a a, C (A i j) * (p * (X (i, k) * w i k)) := by
      rw [gain, mul_sub, Finset.mul_sum, sub_eq_add_neg, C_neg, C_1, neg_one_mul]
      congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hs j i]; ring
    rw [e, reading_add (hf j), reading_const_mul, reading_sum _ (hf j), reading_sum _ (hf j),
      neg_one_mul, ← sub_eq_add_neg]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [reading_sum _ (hf j)]
    exact Finset.sum_congr rfl fun k _ => reading_const_mul _ _ _
  rw [h5, Finset.sum_congr rfl fun j _ => h6 j, Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => h1 i k hk]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h7 : ∑ i, ∑ k ∈ outside a a, ∑ m, A i m * reading a V (f m) (p * (X (i, k) * w i k)) =
      ∑ j, ∑ i, ∑ k ∈ outside a a, A i j * reading a V (f j) (p * (X (i, k) * w i k)) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i =>
      ∑ k ∈ outside a a, A i j * reading a V (f j) (p * (X (i, k) * w i k)))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h7]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
