module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Block

/-!
# Changing all factors of a product of separated blocks

The factors are replaced one after another. Each step contains one
difference and otherwise bounded factors.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection (turn)
open scoped Topology

open Gap.Compact (ApartAt)

variable {m q t : ℕ} {x : Fin m → Site} {A B : Fin m → Observable} {C M ω : ℝ}

/-- The first k factors are replaced. -/
def mixed (A B : Fin m → Observable) (k : ℕ) (i : Fin m) : Observable :=
  if i.val < k then A i else B i

/-- One factor is a difference, the earlier ones are new and the later ones old. -/
def replaced (A B : Fin m → Observable) (k : Fin m) (i : Fin m) : Observable :=
  if i = k then A i - B i else mixed A B k.val i

theorem replaced_eq (x : Fin m → Site) (A B : Fin m → Observable) (k : Fin m) :
    boxWord x (replaced A B k) =
      boxWord x (mixed A B (k.val + 1)) - boxWord x (mixed A B k.val) := by
  classical
  funext σ
  let τ (i : Fin m) := QFTInfra.Lattice.MaximalCorrelation.translate (x i) σ
  change (∏ i, replaced A B k i (τ i)) =
    (∏ i, mixed A B (k.val + 1) i (τ i)) - ∏ i, mixed A B k.val i (τ i)
  have he (F : Fin m → Observable) (hF : ∀ i, i ≠ k → F i = mixed A B k.val i) :
      (∏ i, F i (τ i)) = F k (τ k) * ∏ i ∈ Finset.univ.erase k, mixed A B k.val i (τ i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [hF i (Finset.mem_erase.mp hi).1]
  rw [he (replaced A B k) (fun i hi => ite_eq_right hi),
    he (mixed A B (k.val + 1)) (fun i hi => ?_), he (mixed A B k.val) (fun _ _ => rfl)]
  · have h₁ : replaced A B k k = A k - B k := ite_eq_left rfl
    have h₂ : mixed A B (k.val + 1) k = A k := ite_eq_left (Nat.lt_succ_self _)
    have h₃ : mixed A B k.val k = B k := ite_eq_right (lt_irrefl _)
    rw [h₁, h₂, h₃, Pi.sub_apply, sub_mul]
  · have hne : i.val ≠ k.val := fun h => hi (Fin.ext h)
    unfold mixed
    by_cases h : i.val < k.val
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem telescope_sum (x : Fin m → Site) (A B : Fin m → Observable) :
    boxWord x A - boxWord x B = ∑ k : Fin m, boxWord x (replaced A B k) := by
  have h₀ : mixed A B 0 = B := funext fun i => ite_eq_right (Nat.not_lt_zero _)
  have h₁ : mixed A B m = A := funext fun i => ite_eq_left i.isLt
  simp only [replaced_eq]
  rw [Fin.sum_univ_eq_sum_range (fun k => boxWord x (mixed A B (k + 1)) - boxWord x (mixed A B k)),
    Finset.sum_range_sub (fun k => boxWord x (mixed A B k)), h₀, h₁]

theorem telescope (hC : 0 < C)
    (hc : ∀ n : ℕ, 0 < n → WallGate.Cost betaChi (box (4 * n)) (box n) (cubeWall (4 * n)) C)
    (hap : ApartAt x fun _ => q) (hq : 0 < q) (ht : 0 < t)
    (hin : ∀ i, StatisticalMechanics.move (x i) (box (4 * q)) ⊆ box (t - 1))
    (hA : ∀ i, IsBoundedObservable (A i)) (hB : ∀ i, IsBoundedObservable (B i))
    (ha : ∀ i, DependsOn (A i) (box q : Set Site)) (hb : ∀ i, DependsOn (B i) (box q : Set Site))
    (hM : 1 ≤ M) (h₁ : ∀ i, prediction (A i) q ≤ M)
    (h₂ : ∀ i, prediction (B i) q ≤ M) (h₃ : ∀ i, prediction (A i - B i) q ≤ ω) :
    prediction (boxWord x A - boxWord x B) t ≤ m * (C ^ m * (M ^ m * ω)) := by
  classical
  have hr (k i : Fin m) : IsBoundedObservable (replaced A B k i) ∧
      DependsOn (replaced A B k i) (box q : Set Site) := by
    unfold replaced mixed
    split
    · exact ⟨(hA i).sub (hB i), fun σ τ h => congrArg₂ (· - ·) (ha i h) (hb i h)⟩
    · split
      · exact ⟨hA i, ha i⟩
      · exact ⟨hB i, hb i⟩
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hk (k : Fin m) : prediction (boxWord x (replaced A B k)) t ≤ C ^ m * (M ^ m * ω) := by
    refine (Gap.Infinity.product_price hap (fun _ => hq) ht hin hC (fun _ => hc q hq)
      (fun i => (hr k i).1) (fun i => (hr k i).2)).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_comm]
    have hkk : replaced A B k k = A k - B k := ite_eq_left rfl
    rw [hkk]
    refine mul_le_mul ?_ (h₃ k) (prediction_nonneg _ _) (by positivity)
    refine (Finset.prod_le_prod₀ (g := fun _ => M) (fun i _ => prediction_nonneg _ _)
      (fun i hi => ?_)).trans ?_
    · have hne := (Finset.mem_erase.mp hi).1
      unfold replaced mixed
      rw [ite_eq_right hne]
      split
      · exact h₁ i
      · exact h₂ i
    · rw [Finset.prod_const]
      refine pow_le_pow_right₀ hM ((Finset.card_erase_le).trans_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin]
  rw [telescope_sum]
  have hbd (k : Fin m) : IsBoundedObservable (boxWord x (replaced A B k)) :=
    Transfer.group_bounded (fun i => (hr k i).1) x Finset.univ
  refine (prediction_finsetSum_le t _ hbd Finset.univ).trans ((Finset.sum_le_sum fun k _ => hk k).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
