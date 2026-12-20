module

public import ONModel3D.StatisticalMechanics.Lateral.Array
public import ONModel3D.StatisticalMechanics.Lateral.Limit
public import ONModel3D.StatisticalMechanics.Lateral.Collar

/-! The test bound survives the fixed-section limit and the subsequent
average over a growing box of roots. This is the order of limits in
os/vector/surface.md, lines 78–88. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter MeasureTheory
open scoped Topology

open Prism Prism.Spectrum LayerChain

variable {N : ℕ+} {S B : Finset Site} {k : Fin 3} {β : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}
variable {I : Finset Site}

theorem Long.factors_le (hl : Long β k B μ) (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (a d : C(Pattern N S,ℝ)) (t : Site → ℝ) (h : ∀ x ∈ I, move (foot k x) S ⊆ B)
    (hd : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (move x S) (move y S)) :
    (∫ σ, factors I (probe β k a d) t σ ∂μ.toMeasure) ≤
      Real.exp (penalty β a d * ∑ x ∈ I, t x ^ 2) := by
  obtain ⟨R,hR⟩ := (eventually_subset_box I).exists
  have hi (x : Site) (hx : x ∈ I) :
      -(R:ℤ) ≤ x k ∧ x k < -(R:ℤ) + ((2*R+1:ℕ):ℤ) := by
    have := (PhaseDiagram.Pressure.box_mem_iff _ _).mp (hR hx) k
    omega
  exact hl.integral_le hβ _ _ _ _ (factors_column_le h a d t hβ hB hd _ _ hi)

theorem move_move (p x : Site) (S : Finset Site) : move p (move x S) = move (p+x) S := by
  simp only [move,Finset.map_map]
  congr 1
  ext y : 1
  change p + (x + y) = p + x + y
  exact (add_assoc _ _ _).symm

theorem disjoint_move {U V : Finset Site} (p : Site) (h : Disjoint U V) :
    Disjoint (move p U) (move p V) := by
  refine Finset.disjoint_left.mpr fun z hz hv => ?_
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
  exact Finset.disjoint_left.mp h hx ((mem_move p x).mp hv)

theorem Long.factors_shift_le (hl : Long β k B μ) (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (a d : C(Pattern N S,ℝ)) (t : Site → ℝ) (p : Site)
    (h : ∀ x ∈ I, move (foot k (p+x)) S ⊆ B)
    (hd : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (move x S) (move y S)) :
    (∫ σ, factors I (probe β k a d) t (shift p σ) ∂μ.toMeasure) ≤
      Real.exp (penalty β a d * ∑ x ∈ I, t x ^ 2) := by
  have h' (x : Site) (hx : x ∈ move p I) : move (foot k x) S ⊆ B := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
    exact h z hz
  have hd' (x : Site) (hx : x ∈ move p I) (y : Site) (hy : y ∈ move p I) (hne : x ≠ y) :
      Disjoint (move x S) (move y S) := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
    have hu := disjoint_move p (hd v hv w hw (by rintro rfl; exact hne rfl))
    rw [move_move,move_move] at hu
    exact hu
  have he := hl.factors_le hβ hB a d (fun x => t (-p+x)) h' hd'
  have hs (x : Site) (σ : SpinConfiguration N) : shift (p+x) σ = shift x (shift p σ) := by
    funext y
    simp [shift,add_assoc]
  simpa only [factors_apply,move,Finset.sum_map,Finset.prod_map,Equiv.coe_toEmbedding,
    Equiv.coe_addLeft, neg_add_cancel_left, hs] using he

theorem factors_stationary (hβ : 0 ≤ β)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hS : ∀ y ∈ S, y k = 0) (a d : C(Pattern N S,ℝ))
    (hd : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (move x S) (move y S)) (t : Site → ℝ) :
    (∫ σ, ∏ x ∈ I, (1 + t x * probe β k a d (shift x σ)) ∂ν.toMeasure) ≤
      Real.exp (penalty β a d * ∑ x ∈ I, t x ^ 2) := by
  choose u hl using fun n : ℕ => exists_long N β k (face k (2*n+1))
  let F := factors I (probe β k a d) t
  have ht := ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto ν).comp
    (tendsto_rooted_long hl hu)
  simp_rw [← factors_apply]
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_foot hS I] with n hn
  change (∫ σ, F σ ∂(rooted n (u n)).toMeasure) ≤ _
  rw [integral_rooted n _ F.continuous]
  have hp : 0 < ((box n).card : ℝ) := by rw [PhaseDiagram.Pressure.box_card]; positivity
  rw [div_le_iff₀ hp,mul_comm]
  exact Finset.sum_le_card_nsmul _ _ _ (fun x hx =>
    (hl n).factors_shift_le hβ (face_flat _ _) a d t x (hn x hx) hd) |>.trans_eq
      (nsmul_eq_mul _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
