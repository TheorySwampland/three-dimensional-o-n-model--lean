module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet.Incidence
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.Product
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish.Expand

/-! Binding the two endpoints of a retained label into a single moving insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet

open Finset

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Mirror.Insert (Rule Probe)
open Source (Within Steep Cancels moved gain)

variable {ι α : Type} {R : Rule ι α}

variable {κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {D C : Finset κ} {hit : ι → Finset κ} {s : Finset ι}

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal}
  {M : Motion R} {F : (ι → α) → κ → SpinConfiguration N → ℝ}
  {G : κ → SpinConfiguration N → ℝ} {H : κ → ℝ} {q : ι → α → ℝ} {z : ι → α}

/-- A parameter moves all its own endpoints together and leaves the others fixed. -/
structure Placement (M : Motion R) (hit : ι → Finset κ) (D : Finset κ)
    (F : (ι → α) → κ → SpinConfiguration N → ℝ) (G : κ → SpinConfiguration N → ℝ) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (hit i) (hit j)
  translate : ∀ i, ∀ k ∈ D, k ∈ hit i → ∀ z σ,
    F z k σ = G k (Cumulant.Model.move (M.shift i (z i)) σ)
  fixed : ∀ k ∈ D, ∀ z y, (∀ i, k ∈ hit i → z i = y i) → F z k = F y k

/-- The product of all readings in the moment that share the same parameter. -/
def joint (G : κ → SpinConfiguration N → ℝ) (hit : ι → Finset κ) (D : Finset κ) (i : ι) :=
  ∏ k ∈ D ∩ hit i, G k

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem Placement.subset (h : Placement M hit D F G) (hc : C ⊆ D) : Placement M hit C F G :=
  ⟨h.disjoint, fun i k hk => h.translate i k (hc hk), fun k hk => h.fixed k (hc hk)⟩

omit [Fintype ι] [DecidableEq κ] in
theorem Placement.stable (h : Placement M hit D F G) {i : ι} (hi : ∀ k ∈ D, k ∉ hit i)
    (z : ι → α) (x : α) :
    Finish.moment ν.toMeasure (F (Function.update z i x)) D = Finish.moment ν.toMeasure (F z) D := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => prod_congr rfl fun k hk => ?_)
  exact congrFun (h.fixed k hk _ _ fun j hj =>
    Function.update_of_ne (ne_of_mem_of_not_mem (show j ∈ {l | k ∈ hit l} from hj)
      (show i ∉ {l | k ∈ hit l} from hi k hk)) _ _) σ

variable [Zero α]

omit [Fintype ι] [Zero α] in
theorem Placement.product (h : Placement M hit D F G) (s : Finset ι) (y z : ι → α)
    (σ : SpinConfiguration N) :
    ∏ k ∈ D, F (paste s y z) k σ =
      (∏ i ∈ s, joint G hit D i (Cumulant.Model.move (M.shift i (y i)) σ)) *
        ∏ k ∈ D \ s.biUnion hit, F z k σ := by
  rw [split_product (s := s) _ h.disjoint]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    rw [joint, Finset.prod_apply]
    exact prod_congr rfl fun k hk => by
      rw [h.translate i k (mem_inter.1 hk).1 (mem_inter.1 hk).2, paste, ite_eq_left hi]
  · refine prod_congr rfl fun k hk => congrFun (h.fixed k (mem_sdiff.1 hk).1 _ _ ?_) σ
    intro i hi
    exact ite_eq_right (fun he => (mem_sdiff.1 hk).2 (mem_biUnion.2 ⟨i,he,hi⟩))

theorem Placement.apply (h : Placement M hit D F G) (hq : ι → α → ℝ)
    (s : Finset ι) (z : ι → α) (σ : SpinConfiguration N) :
    Insert.integral R.nodes hq s z (fun y => ∏ k ∈ D, F y k σ) =
      (∏ i ∈ s, moved (M.radius i) (M.kernel i (hq i)) (joint G hit D i) σ) *
        ∏ k ∈ D \ s.biUnion hit, F z k σ := by
  simp only [Insert.integral,h.product, M.apply, ← mul_assoc, ← sum_mul]
  exact congrArg (· * _) (by
    simp only [← prod_mul_distrib]
    exact Box.sample_product R.nodes s (fun i x =>
      hq i x * joint G hit D i (Cumulant.Model.move (M.shift i x) σ)))

omit [DecidableEq κ] in
theorem paste_allowed (hz : z ∈ Fintype.piFinset R.nodes) {y : ι → α}
    (hy : y ∈ sample R.nodes s) : paste s y z ∈ Fintype.piFinset R.nodes := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  by_cases hi : i ∈ s
  · rw [paste,ite_eq_left hi]
    exact (mem_sample.1 hy).1 _ hi
  · rw [paste,ite_eq_right hi]
    exact Fintype.mem_piFinset.1 hz i

theorem Placement.moment (h : Placement M hit D F G)
    (hc : ∀ z ∈ Fintype.piFinset R.nodes, ∀ k ∈ D, Continuous (F z k))
    (hz : z ∈ Fintype.piFinset R.nodes) (q : ι → α → ℝ) (s : Finset ι) :
    Insert.integral R.nodes q s z (fun y => Finish.moment ν.toMeasure (F y) D) =
      ∫ σ, (∏ i ∈ s, moved (M.radius i) (M.kernel i (q i)) (joint G hit D i) σ) *
        ∏ k ∈ D \ s.biUnion hit, F z k σ ∂ν.toMeasure := by
  simp_rw [← h.apply q s z, Insert.integral, Finish.moment]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun _ _ => (integral_const_mul _ _).symm
  · intro y hy
    exact (continuous_const.mul (continuous_finsetProd _ (hc _ (paste_allowed hz hy)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet
end
