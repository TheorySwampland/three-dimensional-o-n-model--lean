module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Matrix.Interpolate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start.Input

/-! The dyadic diameter decomposition also bounds the signed matrix. The operator
norm and the Hilbert–Schmidt norm are controlled on each part before interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Table.Partition Cumulant.Count

variable {α β : Type} [Fintype α] [Fintype β]

theorem bound_abs {M N : α → β → ℝ} {c : ℝ}
    (h : Bound N c) (hle : ∀ p q, |M p q| ≤ N p q) : Bound M c := by
  refine ⟨h.1,fun u v => ?_⟩
  have h₁ := h.2 (fun p => |u p|) (fun q => |v q|)
  simp only [size,sq_abs] at h₁
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ((le_abs_self _).trans h₁))
  refine sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  rw [abs_mul,abs_mul]
  gcongr
  exact hle p q

theorem dyadic_part [DecidableEq β] (M N : Matrix α β ℝ)
    (hle : ∀ p q, |M p q| ≤ N p q) {p σ q : ℝ} (hp : 2 ≤ p) (hσ : 0 < σ) (hq : 1 ≤ q)
    (ht : Schatten.top N ≤ 12*σ)
    (hs : ∑ x, ∑ y, N x y ^ 2 ≤ 27 * q ^ 3 * σ ^ 2) :
    Schatten.norm p M ≤ 324 * (σ * q ^ (3 / p)) := by
  have h : Bound N (12*σ) := bound_iff_top.mpr ⟨by positivity,ht⟩
  have ht' : Schatten.top M ≤ 12*σ := (bound_iff_top.mp (bound_abs h hle)).2
  have hs' : ∑ x, ∑ y, M x y ^ 2 ≤ 27 * q ^ 3 * σ ^ 2 := by
    refine le_trans ?_ hs
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      sq_le_sq.mpr ((hle _ _).trans (le_abs_self _))
  exact (norm_interpolate hp M ht' hs').trans (interpolate_le hp hσ hq)


variable {N : ℕ+} {b : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- Control of any dominated matrix, uniformly over signs and slot masks. -/
def Signed (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (C : ℝ) : Prop :=
  ∀ w : ℝ, 1/R ≤ w → w ≤ 1 → ∀ k : ℕ, 2 ≤ k → k ≤ 3 → ∀ a : Fin k,
  ∀ M : ↥(slab 1 w R) → ({l // l ≠ a} → ↥(slab 1 w R)) → ℝ,
    (∀ x y, |M x y| ≤ |zero i j ν R (slab 1 w R) (glue a x y)|) →
    Cross (13/4) M (C*w^(1/50:ℝ))

theorem signed (h : Setting b ν i j) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1/10000) (C₀ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) (1+η) C₀ R →
    Signed i j ν R C := by
  obtain ⟨C,hC,hpart⟩ := low_part h (ρ := 1+η) (by linarith) (by linarith) C₀
  obtain ⟨G,hG,hgeo⟩ := geometric_small
  refine ⟨324*C*G,by nlinarith,?_⟩
  intro R hR hrec w hw hw₁ k hk hk₁ a M hM
  have hR₀ : (0:ℝ) < R := by exact_mod_cast hR
  have hR₁ : 1/(R:ℝ) ≤ 1 := hw.trans hw₁
  have hw₀ : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hC₀ : 0 < C := by linarith
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk₁' : (k:ℝ) ≤ 3 := by exact_mod_cast hk₁
  let p : ℝ := 13/4
  let X (d : ℕ) := Matrix.of fun (x : ↥(slab 1 w R)) (y : {l // l ≠ a} → ↥(slab 1 w R)) =>
    if level R (fun l => (glue a x y l).val) = d then M x y else 0
  have he : Matrix.of M = ∑ d ∈ range (Nat.log 2 R + 1), X d := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [X, Matrix.of_apply]
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (level_le R _)))]
  have hh (d) (hd : d ∈ range (Nat.log 2 R + 1)) :=
    hpart R hR hrec w 1 hw hR₁ 0 k hk hk₁ a a (1/50) 0 (by norm_num)
      (by linarith) le_rfl (by norm_num) d (Nat.lt_succ_iff.mp (mem_range.mp hd))
  have hle (d x y) : |X d x y| ≤ lowPart i j ν R w a a 0 1 d x y := by
    simp only [X,lowPart,Matrix.of_apply,low_full hw₁]
    split_ifs
    · exact hM x y
    · norm_num
  have hq (d : ℕ) : (1:ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
  have hp : 2 ≤ p := by norm_num [p]
  rw [cross_iff,he]
  change Schatten.norm p _ ≤ _
  refine (Schatten.norm_sum_le (by linarith) _ _).trans ((sum_le_sum fun d hd =>
    dyadic_part _ _ (hle d) hp (by unfold partSize; positivity) (hq d)
      (hh d hd).1 (hh d hd).2).trans ?_)
  let γ : ℝ := (1+η-3/2)*k+1/50+0
  have hγ : γ + 3/p ≤ -(1/20) := by unfold γ p; nlinarith
  calc _ = 324*C*w^(1/50:ℝ) * ∑ d ∈ range (Nat.log 2 R + 1),
          ((2:ℝ) ^ d) ^ (γ + 3 / p) := by
          rw [mul_sum]
          refine sum_congr rfl fun d _ => ?_
          rw [partSize, Real.rpow_add (by positivity) _ (3 / p),Real.one_rpow]
          unfold γ
          ring
    _ ≤ 324*C*w^(1/50:ℝ)*G := mul_le_mul_of_nonneg_left (hgeo _ _ hγ) (by positivity)
    _ = _ := by ring


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
