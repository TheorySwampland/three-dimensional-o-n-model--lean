module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Coefficient
public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Tilt
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Graph

/-! Three transverse directions in the Lee–Yang cone, anisotropy/null (1).
The null vectors j+𝑖k, j−𝑖k and j+𝑖ℓ have pairwise contractions 2, 1, 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open LeeYang
open ExternalField.Decay (graphAction)
open PhaseDiagram.Decay.Fourth.Cone (coefficient_mem)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {u v : E → V} {J : E → ℝ} {w : V → Fin N → ℝ} {j k l : Fin N}
  {P Q R : V → ℝ}

/-- Three real profiles in the free coordinates. -/
def direction (j k l : Fin N) (P Q R : V → ℝ) : Axis V N → ℝ :=
  beam P j + beam Q k + beam R l

omit [Fintype V] in
theorem causal_three (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (hP : 0 ≤ P)
    (h : ∀ x, Q x ^ 2 + R x ^ 2 ≤ P x ^ 2) : direction j k l P Q R ∈ causal V j := by
  refine ⟨by simp [direction], fun x => ?_⟩
  have hj : direction j k l P Q R (some (x,j)) = P x := by simp [direction, beam_some, hjk, hjl]
  have he : ∑ c ∈ Finset.univ.erase j, direction j k l P Q R (some (x,c)) ^ 2 =
      Q x ^ 2 + R x ^ 2 := by
    rw [Finset.sum_eq_add_of_mem k l (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ _⟩)
      (Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ _⟩) hkl]
    · simp [direction, beam_some, hjk.symm, hjl.symm, hkl, hkl.symm]
    · intro c hc hne
      simp [direction, beam_some, (Finset.mem_erase.mp hc).1, hne.1, hne.2]
  rw [hj, he]
  exact ⟨hP x, h x⟩

omit [Fintype V] in
theorem causal_null (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (hf : 0 ≤ P)
    (hg : 0 ≤ Q) (hh : 0 ≤ R) :
    direction j k l (P + Q + R) (P - Q) R ∈ causal V j := by
  refine causal_three hjk hjl hkl (add_nonneg (add_nonneg hf hg) hh) fun x => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  linarith only [mul_nonneg (hf x) (hg x), mul_nonneg (hf x) (hh x), mul_nonneg (hg x) (hh x)]

theorem signal_direction (hjk : j ≠ k) (hjl : j ≠ l) (P Q R : V → ℝ) (σ : V → Spin N) :
    signal j (direction j k l P Q R) σ =
      -Complex.I * (projection P j σ : ℂ) + (projection Q k σ : ℂ) + (projection R l σ : ℂ) := by
  simp [direction, signal_add, signal_projection, phase, hjk.symm, hjl.symm]

theorem signal_odd (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hj : ∀ x, w x j = 0) (hk : ∀ x, w x k = 0) (hl : ∀ x, w x l = 0)
    (P Q R : V → ℝ) (n : ℕ) :
    mean (graphAction u v J w 0) (fun σ => (signal j (direction j k l P Q R) σ ^ (2*n+1)).re) = 0 := by
  let F := fun σ => (signal j (direction j k l P Q R) σ ^ (2*n+1)).re
  have he (σ : V → Spin N) : F (reflect j (reflect k (reflect l σ))) = -F σ := by
    have hs : signal j (direction j k l P Q R) (reflect j (reflect k (reflect l σ))) =
        -signal j (direction j k l P Q R) σ := by
      simp only [signal_direction hjk hjl, projection_reflect, projection_reflect_ne hjk,
        projection_reflect_ne hjl, projection_reflect_ne hkl, projection_reflect_ne hjk.symm,
        projection_reflect_ne hjl.symm, projection_reflect_ne hkl.symm, Complex.ofReal_neg]
      ring
    simp only [F, hs,
      Odd.neg_pow ⟨n,rfl⟩, Complex.neg_re]
  have h : mean (graphAction u v J w 0) F = -mean (graphAction u v J w 0) F := by
    calc
      _ = mean (graphAction u v J w 0) (fun σ => F (reflect j (reflect k (reflect l σ)))) := by
        rw [mean_reflect hl (fun σ => F (reflect j (reflect k σ))),
          mean_reflect hk (fun σ => F (reflect j σ)), mean_reflect hj F]
      _ = _ := by simp only [he, LayerBridge.Capacity.mean_neg]
  change mean _ F = 0
  linarith only [h]

/-- Orders two and six have the same sign change between the exponential
and characteristic-function conventions. -/
theorem signal_sixth (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hj : ∀ x, w x j = 0) (hk : ∀ x, w x k = 0) (hl : ∀ x, w x l = 0)
    (hJ : ∀ e, 0 ≤ J e) (hc : direction j k l P Q R ∈ causal V j) :
    let H := graphAction u v J w 0
    let X := signal j (direction j k l P Q R)
    (-mean H (fun σ => (X σ ^ 6).re)) ≤ 15 * (-mean H (fun σ => (X σ ^ 2).re)) ^ 3 := by
  intro H X
  have hm := coefficient_mem
    (ExternalField.Decay.admits_graphAction u v hJ hj (A := 0) (fun _ _ => le_rfl) (fun _ => rfl)) hc
  have h := coefficient_bound hm (by
    intro n
    rw [signal_odd hjk hjl hkl hj hk hl, zero_div])
  norm_num [Nat.factorial] at h
  unfold H X
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
