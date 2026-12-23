module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit.Bound

/-! Smear some labels of a separated word against continuous profiles and keep the others at converging sites. The lattice sums converge to the integral of the separated limit whenever one integrable envelope is available near coincidences. The filter is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation
open Harmonic (Label kernel kernel_nonneg)
open Harmonic.Limit (Joint value sample window window_compact window_injective)
open Harmonic.Spatial (point index unit unit_pos Lift)
open scoped Topology
variable {κ l : Type} [Fintype κ] [Fintype l] {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {n : ℕ}

theorem index_point (n : ℕ) (x : Site) : index n (point n x) = x := by
  funext i
  simp [index,point,ConstructiveQFT.Model.Ising3D.ScalingLimit.translationSite,
    ConstructiveQFT.Model.Ising3D.ScalingLimit.latticePoint,mul_div_cancel_left₀ _ (unit_pos n).ne']

/-- The product of the profiles times the word, on the cells. -/
def integrand (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (p : κ → Point 2 → ℝ)
    (q : κ ⊕ l → Label) (z : l → Site) (x : κ → Site) :=
  (∏ k, p k (point n (x k))) * kernel ν (2^n) q (Sum.elim x z)

def smear (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (p : κ → Point 2 → ℝ)
    (q : κ ⊕ l → Label) (z : l → Site) :=
  (((2:ℝ)^n)^3)⁻¹^Fintype.card κ * ∑' x : κ → Site, integrand ν n p q z x

/-- The separated value multiplied by the profiles. -/
def weighted (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α) (v : α → ℕ)
    (p : κ → Point 2 → ℝ) (q : κ ⊕ l → Label) (Y : κ ⊕ l → Point 2) :=
  (∏ k, p k (Y (.inl k))) * value ν f v q Y

/-- The configuration read on the lattice at the point X. -/
def snapped (n : ℕ) (z : l → Site) (X : κ → Point 2) : κ ⊕ l → Point 2 :=
  Sum.elim (fun k => point n (index n (X k))) fun i => point n (z i)

theorem integrand_cells (n : ℕ) (p : κ → Point 2 → ℝ) (q : κ ⊕ l → Label) (z : l → Site)
    (X : κ → Point 2) :
    integrand ν n p q z (cells n X) =
      (∏ k, p k (snapped n z X (.inl k))) * sample ν q n (snapped n z X) := by
  rw [integrand,sample]
  congr 2
  funext i
  cases i <;> exact (index_point ..).symm

theorem snapped_near {z : α → l → Site} {Z : l → Point 2} (hz : Lift f v z Z) (hv : Tendsto v f atTop)
    {δ : ℝ} (hd : 0 < δ) : ∀ᶠ a in f, ∀ X : κ → Point 2,
      dist (snapped (v a) (z a) X) (Sum.elim X Z) ≤ δ := by
  have h₁ := (Harmonic.Spatial.unit_zero hv).eventually (ge_mem_nhds hd)
  have h₂ : ∀ᶠ a in f, ∀ i, dist (point (v a) (z a i)) (Z i) < δ :=
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hz i) δ hd
  filter_upwards [h₁,h₂] with a h h' X
  refine (dist_pi_le_iff hd.le).mpr fun i => ?_
  cases i with
  | inl k => exact (dist_eq_norm _ _ |>.trans_le (Harmonic.Volume.snap ..)).trans h
  | inr i => exact (h' i).le

/-- Uniform convergence on each separated window. -/
theorem uniform_smear [f.NeBot] (h : Joint ν η f v) {p : κ → Point 2 → ℝ} (hp : ∀ k, Continuous (p k))
    (q : κ ⊕ l → Label) {z : α → l → Site} {Z : l → Point 2} (hz : Lift f v z Z) (m : ℕ) :
    TendstoUniformlyOn (fun a X => integrand ν (v a) p q (z a) (cells (v a) X))
      (fun X => weighted ν f v p q (Sum.elim X Z)) f {X | Sum.elim X Z ∈ window (κ ⊕ l) m} := by
  have hc := window_compact (κ ⊕ l) (m+1)
  have hi : ∀ Y ∈ window (κ ⊕ l) (m+1), Function.Injective Y := fun _ => window_injective
  have hP : Continuous fun Y : κ ⊕ l → Point 2 => ∏ k, p k (Y (.inl k)) := by fun_prop
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hP.continuousOn
  have hH : UniformContinuousOn (weighted ν f v p q) (window (κ ⊕ l) (m+1)) :=
    hc.uniformContinuousOn_of_continuous (hP.continuousOn.mul (h.continuous q hi))
  have hu := h.uniform q hi hc
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  rw [Metric.uniformContinuousOn_iff_le] at hH
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := hH (ε/4) (by positivity)
  have hM₀ : 0 < |M|+1 := by positivity
  let t := min δ (1/(2*((m:ℝ)+1)*(m+2)))
  have ht : 0 < t := lt_min hd (by positivity)
  filter_upwards [hu (ε/(4*(|M|+1))) (by positivity),snapped_near (κ := κ) hz h.grows ht] with a ha hs X hX
  have hb := hs X
  have hY : snapped (v a) (z a) X ∈ window (κ ⊕ l) (m+1) := by
    refine ⟨?_,fun i j hij => ?_⟩
    · rw [Metric.mem_closedBall]
      refine (dist_triangle _ (Sum.elim X Z) _).trans ?_
      have h₁ := Metric.mem_closedBall.mp hX.1
      have h₂ : t ≤ 1 := (min_le_right _ _).trans ((div_le_one (by positivity)).mpr (by nlinarith only [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]))
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hb,h₁,h₂]
    · have h₁ := hX.2 i j hij
      have h₂ := (dist_le_pi_dist (snapped (v a) (z a) X) (Sum.elim X Z) i).trans hb
      have h₃ := (dist_le_pi_dist (snapped (v a) (z a) X) (Sum.elim X Z) j).trans hb
      have h₄ : t ≤ 1/(2*((m:ℝ)+1)*(m+2)) := min_le_right _ _
      have h₅ := dist_triangle4 (Sum.elim X Z i) (snapped (v a) (z a) X i) (snapped (v a) (z a) X j) (Sum.elim X Z j)
      rw [dist_comm (Sum.elim X Z i) (snapped (v a) (z a) X i)] at h₅
      have h₆ : 1/((m:ℝ)+1) - 2*(1/(2*((m:ℝ)+1)*(m+2))) = 1/((m:ℝ)+2) := by field_simp; ring
      rw [Nat.cast_add,Nat.cast_one,show (m:ℝ)+1+1 = m+2 by ring]
      linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
  have hX' : Sum.elim X Z ∈ window (κ ⊕ l) (m+1) := by
    refine ⟨Metric.closedBall_subset_closedBall (by push_cast; linarith only []) hX.1,fun i j hij => le_trans ?_ (hX.2 i j hij)⟩
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith only [])
  have h₁ := hδ _ hX' _ hY (by rw [dist_comm]; exact hb.trans (min_le_left _ _))
  have h₂ := ha _ hY
  rw [integrand_cells]
  refine (dist_triangle _ (weighted ν f v p q (snapped (v a) (z a) X)) _).trans_lt ?_
  have h₃ : dist (weighted ν f v p q (snapped (v a) (z a) X))
      ((∏ k, p k (snapped (v a) (z a) X (.inl k))) * sample ν q (v a) (snapped (v a) (z a) X)) ≤ ε/4 := by
    rw [weighted,Real.dist_eq,← mul_sub,abs_mul]
    have hm := hM _ hY
    rw [Real.norm_eq_abs] at hm
    refine (mul_le_mul (hm.trans ((le_abs_self M).trans (by linarith only []))) h₂.le (abs_nonneg _) hM₀.le).trans_eq ?_
    field_simp
  linarith only [h₁,h₃,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
