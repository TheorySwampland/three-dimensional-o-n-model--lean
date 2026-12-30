module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! Bounded families of vectors over an arbitrary set of parameters. An
analytic function acts on them analytically near a constant family, so
that all bounds are uniform in the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open BoundedContinuousFunction Filter Chart
open scoped Topology

/-- Bounded families over an arbitrary set of parameters. -/
def Fam (U E : Type*) [NormedAddCommGroup E] := Table.Label U →ᵇ E

variable {U E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

instance : NormedAddCommGroup (Fam U E) := inferInstanceAs (NormedAddCommGroup (Table.Label U →ᵇ E))
instance [NormedSpace ℝ E] : NormedSpace ℝ (Fam U E) :=
  inferInstanceAs (NormedSpace ℝ (Table.Label U →ᵇ E))
instance [CompleteSpace E] : CompleteSpace (Fam U E) :=
  inferInstanceAs (CompleteSpace (Table.Label U →ᵇ E))
instance : CoeFun (Fam U E) fun _ => U → E :=
  ⟨fun f u => (show Table.Label U →ᵇ E from f) (Table.Label.of u)⟩

namespace Fam

@[ext] theorem ext {x y : Fam U E} (h : ∀ u, x u = y u) : x = y :=
  BoundedContinuousFunction.ext fun u => h u.val

theorem norm_apply (x : Fam U E) (u : U) : ‖x u‖ ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm (show Table.Label U →ᵇ E from x) _

def of (f : U → E) (C : ℝ) (h : ∀ u, ‖f u‖ ≤ C) : Fam U E :=
  ofNormedAddCommGroupDiscrete (fun u : Table.Label U => f u.val) C fun u => h u.val

theorem norm_of {f : U → E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ u, ‖f u‖ ≤ C) : ‖of f C h‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).mpr fun u => h u.val

/-- The family with one value. -/
def const (U : Type*) (x : E) : Fam U E := of (fun _ => x) ‖x‖ fun _ => le_rfl

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

def eval (u : U) : Fam U E →L[ℝ] E :=
  LinearMap.mkContinuous ⟨⟨fun x => x u,fun _ _ => rfl⟩,fun _ _ => rfl⟩ 1 fun x => by
    rw [one_mul]
    exact norm_apply x u

/-- Apply a bounded linear map to every value. -/
def map (L : E →L[ℝ] F) : Fam U E →L[ℝ] Fam U F :=
  LinearMap.mkContinuous
    { toFun := fun x => of (fun u => L (x u)) (‖L‖ * ‖x‖) fun u =>
        (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_apply x u) (norm_nonneg L))
      map_add' := fun x y => by ext u; exact map_add L _ _
      map_smul' := fun a x => by ext u; exact map_smul L _ _ } ‖L‖ fun x =>
    norm_of (by positivity) fun u =>
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_apply x u) (norm_nonneg L))

theorem map_apply (L : E →L[ℝ] F) (x : Fam U E) (u : U) : map L x u = L (x u) := rfl

/-- A multilinear map acts on bounded families, value by value. -/
def multi {n : ℕ} (p : E [×n]→L[ℝ] F) : Fam U E [×n]→L[ℝ] Fam U F :=
  MultilinearMap.mkContinuous
    { toFun := fun x => of (fun u => p fun i => x i u) (‖p‖ * ∏ i, ‖x i‖) fun u =>
        (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
          (fun _ _ => norm_nonneg _) fun i _ => norm_apply (x i) u) (norm_nonneg p))
      map_update_add' := fun x i a c => by
        ext u
        have h (z : Fam U E) : (fun j => Function.update x i z j u) =
            Function.update (fun j => x j u) i (z u) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        change p (fun j => Function.update x i (a+c) j u) =
          p (fun j => Function.update x i a j u) + p (fun j => Function.update x i c j u)
        rw [h,h,h]
        exact p.map_update_add _ _ _ _
      map_update_smul' := fun x i a c => by
        ext u
        have h (z : Fam U E) : (fun j => Function.update x i z j u) =
            Function.update (fun j => x j u) i (z u) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        change p (fun j => Function.update x i (a • c) j u) =
          a • p (fun j => Function.update x i c j u)
        rw [h,h]
        exact p.map_update_smul _ _ _ _ } ‖p‖ fun x =>
    norm_of (by positivity) fun u =>
      (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun _ _ => norm_nonneg _) fun i _ => norm_apply (x i) u) (norm_nonneg p))

theorem multi_apply {n : ℕ} (p : E [×n]→L[ℝ] F) (x : Fin n → Fam U E) (u : U) :
    multi p x u = p fun i => x i u := rfl

theorem multi_norm {n : ℕ} (p : E [×n]→L[ℝ] F) : ‖(multi p : Fam U E [×n]→L[ℝ] Fam U F)‖ ≤ ‖p‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg p) _

open scoped Classical in
/-- Apply a function to every value, as long as the result is bounded. -/
def lift (f : E → F) (x : Fam U E) : Fam U F :=
  if h : ∃ C, ∀ u, ‖f (x u)‖ ≤ C then of (fun u => f (x u)) h.choose h.choose_spec else 0

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem lift_apply {f : E → F} {x : Fam U E} (h : ∃ C, ∀ u, ‖f (x u)‖ ≤ C) (u : U) :
    lift f x u = f (x u) := by
  rw [lift,dite_eq_left h]
  rfl

/-- An analytic function acts analytically on bounded families near a
constant one. -/
theorem lift_analytic [CompleteSpace F] {f : E → F} {o : E} (h : AnalyticAt ℝ f o) :
    AnalyticAt ℝ (lift f : Fam U E → Fam U F) (const U o) ∧
      ∀ᶠ x : Fam U E in 𝓝 (const U o), ∀ u, lift f x u = f (x u) := by
  obtain ⟨r,hr,C,p,hp,hc⟩ := exists_majorant h
  have hC : 0 ≤ C := (norm_nonneg (p 1)).trans (by simpa using hc 0)
  let q : FormalMultilinearSeries ℝ (Fam U E) (Fam U F) := fun n => multi (p n)
  have hqn (n : ℕ) (y : Fam U E) (hy : ‖y‖ < r) :
      ‖q (n+1) fun _ => y‖ ≤ (C*r) * (1/2)^n := by
    calc
      _ ≤ ‖q (n+1)‖ * ∏ _ : Fin (n+1), ‖y‖ := (q (n+1)).le_opNorm _
      _ ≤ ‖p (n+1)‖ * r^(n+1) := by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        exact mul_le_mul (multi_norm _) (pow_le_pow_left₀ (norm_nonneg y) hy.le _) (by positivity)
          (norm_nonneg _)
      _ = (‖p (n+1)‖ * (2*r)^n) * r * (1/2)^n := by
        rw [mul_pow,pow_succ,one_div,inv_pow]
        field_simp
      _ ≤ _ := by gcongr; exact hc n
  have hball (y : Fam U E) (hy : ‖y‖ < r) (u : U) : ‖y u‖ < r := (norm_apply y u).trans_lt hy
  have hsum (y : Fam U E) (hy : ‖y‖ < r) : Summable fun n => q n fun _ => y := by
    refine (summable_nat_add_iff 1).mp ?_
    exact .of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      fun n => hqn n y hy
  have hval (y : Fam U E) (hy : ‖y‖ < r) (u : U) :
      (∑' n, q n fun _ => y) u = f (o + y u) := by
    have h₁ := (eval (E := F) u).hasSum (hsum y hy).hasSum
    have h₂ := hp.hasSum (y := y u) (by
      rw [Metric.mem_eball,edist_dist,dist_zero_right]
      exact ENNReal.ofReal_lt_ofReal_iff hr |>.mpr (hball y hy u))
    exact h₁.unique h₂
  have hlift (y : Fam U E) (hy : ‖y‖ < r) : lift f (const U o + y) = ∑' n, q n fun _ => y := by
    ext u
    rw [hval y hy u]
    refine lift_apply ⟨‖∑' n, q n fun _ => y‖,fun v => ?_⟩ u
    change ‖f (o + y v)‖ ≤ _
    rw [← hval y hy v]
    exact norm_apply _ v
  constructor
  · refine ⟨q,ENNReal.ofReal r,?_,ENNReal.ofReal_pos.mpr hr,fun {y} hy => ?_⟩
    · rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
      refine q.le_radius_of_bound (‖q 0‖ + C*r) (r := ⟨r,hr.le⟩) fun n => ?_
      · cases n with
        | zero =>
          rw [pow_zero,mul_one]
          exact le_add_of_nonneg_right (by positivity)
        | succ n =>
          calc
            _ ≤ ‖p (n+1)‖ * r^(n+1) :=
              mul_le_mul_of_nonneg_right (multi_norm _) (by positivity)
            _ = (‖p (n+1)‖ * (2*r)^n) * r * (1/2)^n := by
              rw [mul_pow,pow_succ,one_div,inv_pow]
              field_simp
            _ ≤ C*r*1 := by
              gcongr
              · exact hc n
              · exact pow_le_one₀ (by norm_num) (by norm_num)
            _ ≤ _ := by rw [mul_one]; exact le_add_of_nonneg_left (norm_nonneg _)
    · rw [Metric.mem_eball,edist_dist,dist_zero_right] at hy
      have hy' : ‖y‖ < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hy
      rw [hlift y hy']
      exact (hsum y hy').hasSum
  · filter_upwards [Metric.ball_mem_nhds (const U o) hr] with x hx u
    rw [mem_ball_iff_norm] at hx
    have h₁ : const U o + (x - const U o) = x := add_sub_cancel _ _
    have h₂ := hlift _ hx
    rw [h₁] at h₂
    refine (congrArg (fun z : Fam U F => z u) h₂).trans ((hval _ hx u).trans ?_)
    change f (o + (x u - o)) = f (x u)
    rw [add_sub_cancel]

end Fam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
