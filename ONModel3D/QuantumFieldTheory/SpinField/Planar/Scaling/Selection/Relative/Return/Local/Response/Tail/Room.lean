module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Tail.Flow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.Matrix

/-! Compact families of configurations with room between their points, and elementary
bounds for distances and logarithms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open UniqueCFT.Rigidity.Ward (Position)
open UniqueCFT.Rigidity.Profile (Config separation place)
open Finset Set
open scoped Matrix

/-- Entries are bounded by the Euclidean square. -/
theorem entry_square (x : Position) (k : Fin 3) : (x k)^2 ≤ x ⬝ᵥ x := by
  rw [sq]
  exact single_le_sum (f := fun k => x k*x k) (fun k _ => mul_self_nonneg _) (mem_univ k)

theorem square_lower (x : Position) : ‖x‖^2 ≤ x ⬝ᵥ x := by
  have h : ‖x‖ ≤ √(x ⬝ᵥ x) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun k => by
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (entry_square x k)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt ((sq_nonneg _).trans (entry_square x 0)))

theorem square_far (x y : Position) : (x ⬝ᵥ x)/2-y ⬝ᵥ y ≤ (x-y) ⬝ᵥ (x-y) := by
  have h : 0 ≤ ∑ k, (x k-2*y k)^2 := sum_nonneg fun k _ => sq_nonneg _
  have h₁ : (x-y) ⬝ᵥ (x-y)-((x ⬝ᵥ x)/2-y ⬝ᵥ y) = (∑ k, (x k-2*y k)^2)/2 := by
    simp only [dotProduct,Fin.sum_univ_three,Pi.sub_apply]
    ring
  linarith

theorem log_power (k : ℕ) : ∃ C ≥ (0:ℝ), ∀ N : ℝ, 1 ≤ N → (1+Real.log (2*N))^k ≤ C*N^(1/2:ℝ) := by
  let ε : ℝ := 1/(2*(k+1))
  have hε : 0 < ε := by positivity
  refine ⟨(1+1/ε)^k*2^(1/2:ℝ),by positivity,fun N hN => ?_⟩
  have hN₂ : (1:ℝ) ≤ 2*N := by linarith
  have h₀ : 0 ≤ Real.log (2*N) := Real.log_nonneg hN₂
  have h₁ : 1+Real.log (2*N) ≤ (1+1/ε)*(2*N)^ε := by
    have h₂ := Real.log_le_rpow_div (by linarith : 0 ≤ 2*N) hε
    have h₃ : 1 ≤ (2*N)^ε := Real.one_le_rpow hN₂ hε.le
    have h₄ : (1+1/ε)*(2*N)^ε = (2*N)^ε+(2*N)^ε/ε := by ring
    linarith
  calc
    _ ≤ ((1+1/ε)*(2*N)^ε)^k := pow_le_pow_left₀ (by linarith) h₁ k
    _ = (1+1/ε)^k*(2*N)^(ε*k) := by rw [mul_pow,← Real.rpow_natCast ((2*N)^ε),← Real.rpow_mul (by linarith)]
    _ ≤ (1+1/ε)^k*(2*N)^(1/2:ℝ) := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₂ ?_) (by positivity)
      change 1/(2*((k:ℝ)+1))*k ≤ 1/2
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) two_pos]
      linarith
    _ = _ := by rw [Real.mul_rpow two_pos.le (by linarith),mul_assoc]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- Configurations with bounded points and gaps bounded below. -/
def roomy (κ : Type*) (M δ : ℝ) : Set (Config κ) :=
  {X | (∀ p, place X p ⬝ᵥ place X p ≤ M) ∧ ∀ p q, p ≠ q → δ ≤ (place X p-place X q) ⬝ᵥ (place X p-place X q)}

theorem roomy_compact {κ : Type*} [Fintype κ] {M : ℝ} (δ : ℝ) : IsCompact (roomy κ M δ) := by
  have hc (p : κ) : Continuous fun X : Config κ => place X p := UniqueCFT.Rigidity.Profile.continuous_place p
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h₁ : IsClosed {X : Config κ | ∀ p, place X p ⬝ᵥ place X p ≤ M} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p => isClosed_le ((hc p).dotProduct (hc p)) continuous_const
    have h₂ : IsClosed {X : Config κ | ∀ p q, p ≠ q → δ ≤ (place X p-place X q) ⬝ᵥ (place X p-place X q)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun _ =>
        isClosed_le continuous_const (((hc p).sub (hc q)).dotProduct ((hc p).sub (hc q)))
    exact h₁.inter h₂
  · refine (Metric.isBounded_closedBall (x := (0 : Config κ)) (r := 1+|M|)).subset fun X hX => ?_
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have h₁ := (entry_square (place X j.1) j.2).trans (hX.1 j.1)
    have h₂ : (X j)^2 ≤ |M| := h₁.trans (le_abs_self M)
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (h₂.trans (by nlinarith [abs_nonneg M])) (by positivity)

theorem roomy_region {κ : Type*} [Fintype κ] [DecidableEq κ] [Nontrivial κ] (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    roomy κ M δ ⊆ (separation κ).region := by
  intro X hX
  change 0 < UniqueCFT.Rigidity.Profile.least X
  obtain ⟨i,j,hij,he⟩ := UniqueCFT.Rigidity.Profile.least_eq X
  rw [he]
  refine dist_pos.mpr fun h => ?_
  have h₁ := hX.2 i j hij
  rw [h,sub_self,zero_dotProduct] at h₁
  exact hδ.not_ge h₁

theorem compact_roomy {A : Set (Config ι)} (hA : IsCompact A) (hr : A ⊆ (separation ι).region) :
    ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧ A ⊆ roomy ι M δ := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0,1,le_rfl,one_pos,Set.empty_subset _⟩
  obtain ⟨C,hC⟩ := hA.exists_bound_of_continuousOn (f := fun X => ∑ i, place X i ⬝ᵥ place X i)
    (continuous_finsetSum _ fun i _ => (UniqueCFT.Rigidity.Profile.continuous_place i).dotProduct
      (UniqueCFT.Rigidity.Profile.continuous_place i)).continuousOn
  obtain ⟨x,hx,hm⟩ := hA.exists_isMinOn hne (separation ι).continuous.continuousOn
  have hx₀ : 0 < (separation ι).val x := hr hx
  refine ⟨|C|,((separation ι).val x)^2,abs_nonneg _,by positivity,fun X hX => ⟨fun i => ?_,fun i j hij => ?_⟩⟩
  · have h₁ := (le_abs_self _).trans (hC X hX)
    exact (single_le_sum (f := fun i => place X i ⬝ᵥ place X i)
      (fun i _ => (sq_nonneg _).trans (square_lower (place X i))) (mem_univ i)).trans (h₁.trans (le_abs_self C))
  · have h₁ := UniqueCFT.Rigidity.Profile.le_separation_iff.mp (hm hX) i j hij
    rw [dist_eq_norm] at h₁
    exact (pow_le_pow_left₀ hx₀.le h₁ 2).trans (square_lower _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
