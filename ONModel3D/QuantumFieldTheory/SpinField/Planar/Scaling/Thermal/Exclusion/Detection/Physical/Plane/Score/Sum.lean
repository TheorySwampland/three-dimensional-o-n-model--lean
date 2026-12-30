module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score.Weight

/-! Sum the two errors over a finite randomized partition.
The alphabet size multiplies the freely chosen smoothing width
only. The absolute continuity test stays between zero and one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score

open Filter MeasureTheory Critical Uniqueness
open Wall (Pair vacuum rim)
open Wall.Separation (fieldMeasure Decision Annulus Clear)
open Wall.Separation.Patch
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {Q : FieldLaw 2} {h : Realizes ν S p u Q} {t : ℝ}
    {ι I : Type*} {l : Filter ι} {j : ι → ℕ} {g : Sheet h l j t I}
    {L B D H J T R : ι → Set Site} {ρ η : ι → Measure (SpinConfiguration 2)}
    {X Y Z : ι → Reading} {ε a b : ℝ}

variable {α : Type} [Fintype α] {U V W : α → Reading}
    {E F G K O : Set Site}

structure Partition (U : α → Reading) : Prop where
  valid : ∀ i, Valid (U i)
  total : ∀ σ, ∑ i, U i σ = 1

def pair (U V : α → Reading) : Reading := fun σ => ∑ i, U i σ * V i σ

def applyWeight (a b : ℝ) (G K : Set Site) (U : α → Reading) :=
  fun i => weight a b G K (U i)

def missed (V W : α → Reading) := fun i σ => V i σ * (1-W i σ)

theorem Partition.pair_valid (hu : Partition U) (hv : ∀ i, Valid (V i)) : Valid (pair U V) := by
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => ((hu.valid i).mul (hv i)).1),fun σ => ?_⟩
  exact ⟨Finset.sum_nonneg (fun i _ => (((hu.valid i).mul (hv i)).2 σ).1),
    (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right ((hu.valid i).2 σ).1
      ((hv i).2 σ).2)).trans_eq (hu.total σ)⟩

omit [Fintype α] in
theorem missed_valid (hv : ∀ i, Valid (V i)) (hw : ∀ i, Valid (W i)) :
    ∀ i, Valid (missed V W i) :=
  fun i => (hv i).mul (hw i).complement

theorem missed_on (hE : E ⊆ O) (hG : G ⊆ O) (hu : ∀ i, DependsOn (U i) E)
    (hv : ∀ i, DependsOn (V i) G) (hw : ∀ i, DependsOn (W i) G) :
    DependsOn (pair U (missed V W)) O := by
  intro σ τ hs
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold missed
  rw [(hu i).mono hE hs,(hv i).mono hG hs,(hw i).mono hG hs]

theorem Partition.keep (hu : Partition U) (ha : 0 < a) (hb : 0 < b) (G K : Set Site) :
    (∫ σ, pair U (applyWeight a b G K U) σ ∂vacuum) ≤ a + Fintype.card α * b := by
  rw [show pair U (applyWeight a b G K U) =
    (fun σ => ∑ i, U i σ * weight a b G K (U i) σ) from rfl]
  rw [integral_finsetSum _ (fun i _ => ((hu.valid i).mul (weight_valid a b G K (hu.valid i))).int _)]
  refine (Finset.sum_le_sum (fun i _ => weight_keep ha hb G K (hu.valid i))).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,
    ← integral_finsetSum _ (fun i _ => (hu.valid i).int _)]
  simp [hu.total]

theorem Partition.drop (hu : Partition U) (hv : ∀ i, Valid (V i)) (ha : 0 < a) (hb : 0 < b)
    (he : E ∩ F ⊆ K) (hg : G ⊆ F)
    (hs : ∀ i, DependsOn (U i) E) (ht : ∀ i, DependsOn (V i) G) :
    a * (∫ σ, pair U (missed V (applyWeight a b G K U)) σ ∂replaced F K) ≤
      ∫ σ, pair U V σ ∂vacuum := by
  have hw (i) : Valid (applyWeight a b G K U i) := weight_valid a b G K (hu.valid i)
  unfold pair
  rw [integral_finsetSum _ (fun i _ => ((hu.valid i).mul (missed_valid hv hw i)).int _),
    Finset.mul_sum,integral_finsetSum _ (fun i _ => ((hu.valid i).mul (hv i)).int _)]
  exact Finset.sum_le_sum fun i _ => weight_drop ha hb he hg (hu.valid i) (hv i) (hs i) (ht i)

theorem Partition.compare (hu : Partition U) (hv : ∀ i, Valid (V i)) (hw : ∀ i, Valid (W i))
    (μ : Measure (SpinConfiguration 2)) [IsFiniteMeasure μ] :
    (∫ σ, 1 - pair U W σ ∂μ) ≤
      (∫ σ, 1 - pair U V σ ∂μ) + ∫ σ, pair U (missed V W) σ ∂μ := by
  have hx := (hu.pair_valid hv).complement.int μ
  have hy := (hu.pair_valid (missed_valid hv hw)).int μ
  rw [← integral_add hx hy]
  refine integral_mono ((hu.pair_valid hw).complement.int μ) (hx.add hy) fun σ => ?_
  dsimp only [Pi.add_apply]
  have hh : pair U V σ ≤ pair U W σ + pair U (missed V W) σ := by
    unfold pair
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold missed
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ((hv i).2 σ).2) ((hw i).2 σ).1])
      ((hu.valid i).2 σ).1
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score
end
