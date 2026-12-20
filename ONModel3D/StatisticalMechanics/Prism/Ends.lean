module

public import ONModel3D.StatisticalMechanics.Prism.Cut
public import ONModel3D.StatisticalMechanics.Prism.Volume

/-! Single-row endpoints and the joint law at any transverse cut of an
ordinary free column, ising-ii/prism/bridge.md, lines 3–8 and 42–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {B S : Finset Site}
  {ρ μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem hasEnd_first (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (t : ℤ) (n : ℕ) : HasEnd ρ hβ k B t n t := by
  induction n generalizing t with
  | zero => exact hasEnd_zero hρ hβ _ _ _
  | succ n ih =>
    intro F
    have h := integral_cut hρ hβ hB t 0 n (by simpa using hasEnd_zero hρ hβ k B t)
      (ih (t+0+1)) (F.comp ⟨Prod.fst,continuous_fst⟩)
    have he (x : Pattern N B) :
        (∫ y, (spin N B hβ).density 0 n (x,y) ∂reference N B) =
          endWeight N B β x * (spin N B hβ).state (n+1) x := by
      have h' := (spin N B hβ).integrate_right 0 n x
      rw [Transfer.state_zero] at h'
      exact h'
    simpa only [Nat.cast_zero,add_zero,zero_add,show 1+n=n+1 by omega,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,integral_const_mul,he] using h

theorem hasEnd_last (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (t : ℤ) (m : ℕ) : HasEnd ρ hβ k B t m (t+m) := by
  induction m with
  | zero => simpa using hasEnd_zero hρ hβ k B t
  | succ m ih =>
    intro F
    let A := spin N B hβ
    have h := integral_cut hρ hβ hB t m 0 ih (hasEnd_zero hρ hβ _ _ _)
      (F.comp ⟨Prod.snd,continuous_snd⟩)
    simp only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,Nat.add_zero] at h
    have hc : Continuous (fun z : Pattern N B × Pattern N B => F z.2 * A.density m 0 z) :=
      (F.continuous.comp continuous_snd).mul (A.density m 0).continuous
    have hi := hc.integrable_of_hasCompactSupport
      (μ := (reference N B).prod (reference N B)) (.of_compactSpace _)
    rw [Nat.cast_succ,← add_assoc,h]
    rw [integral_integral_swap (f := fun x y => F y * A.density m 0 (x,y)) hi]
    have he (y : Pattern N B) :
        (∫ x, A.density m 0 (x,y) ∂reference N B) = endWeight N B β y * A.state (m+1) y := by
      have h' := A.integrate_left m 0 y
      rw [Transfer.state_zero,mul_comm] at h'
      exact h'
    simp only [integral_const_mul,he]
    rfl

theorem integral_column_pair (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (t : ℤ) (m n : ℕ) (F : C(Pattern N B × Pattern N B,ℝ)) :
    (∫ σ, F (rowAt k B (t+m) σ,rowAt k B (t+m+1) σ) *
      freeWeight β (column k B t (m+1+n)) σ ∂ρ.toMeasure) =
      ∫ x, ∫ y, F (x,y) * (spin N B hβ).density m n (x,y)
        ∂reference N B ∂reference N B :=
  integral_cut hρ hβ hB t m n (hasEnd_last hρ hβ hB _ _) (hasEnd_first hρ hβ hB _ _) F

theorem integral_column (hρ : IsGibbsState 0 ρ) (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (t : ℤ) (n : ℕ) :
    (∫ σ, freeWeight β (column k B t n) σ ∂ρ.toMeasure) = (spin N B hβ).partition n := by
  simpa only [ContinuousMap.one_apply,one_mul,Transfer.partition,Transfer.pairing,spin_ρ,spin_b]
    using hasEnd_first hρ hβ hB t n 1

theorem partition_eq (N : ℕ+) (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0) (t : ℤ) (n : ℕ) :
    (spin N B hβ).partition n =
      ∫ η, weight β (column k B t n) 0 η ∂reference N (column k B t n) := by
  obtain ⟨ρ,hρ⟩ := exists_gibbs N 0
  exact (integral_column hρ hβ hB t n).symm.trans (integral_freeWeight hρ _ _)

theorem edge_eq_volume (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (t : ℤ) (m n : ℕ) (τ : SpinConfiguration N) (F : C(Pattern N B × Pattern N B,ℝ)) :
    (∫ σ, F (rowAt k B (t+m) σ,rowAt k B (t+m+1) σ)
      ∂(volumeLaw β (column k B t (m+1+n)) 0 τ).toMeasure) =
      ∫ z, F z ∂((spin N B hβ).edge m n).toMeasure := by
  obtain ⟨ρ,hρ⟩ := exists_gibbs N 0
  let G : C(SpinConfiguration N,ℝ) := ⟨fun σ => F (rowAt k B (t+m) σ,rowAt k B (t+m+1) σ),
    F.continuous.comp ((continuous_rowAt _ _ _).prodMk (continuous_rowAt _ _ _))⟩
  refine (integral_volume_of_reference hρ β _ τ G (depends_column_pair k B t m n F)).trans ?_
  rw [integral_column hρ hβ hB,Transfer.integral_edge_pair,spin_ρ]
  exact congrArg (· / _) (integral_column_pair hρ hβ hB t m n F)

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
