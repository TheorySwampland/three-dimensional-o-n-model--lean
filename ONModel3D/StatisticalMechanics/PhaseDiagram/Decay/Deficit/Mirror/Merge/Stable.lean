module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Probe

/-! The uniform estimate once the target is separated from all the other centers.
This reuses the single-block estimate of the cumulant tower. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Cumulant (avg)
open Cumulant.Model (Param kernel Apart)

/-- The extra insertion in the merging theorem is unused for mirror moments. -/
def padded (x : ι → Site) : Option ι → Site := fun j => j.elim 0 x

variable {P : Param} {l : ℕ} {θ : Site →₀ ℝ} {F : SpinConfiguration N → ℝ} {A : ℝ}

theorem probe_cap_eq (hi : i ∉ D) :
    ∏ j ∈ insert i D, probeCap i K A B j = mass K * (A * ∏ j ∈ D, B j) := by
  rw [prod_insert hi, probeCap, ite_eq_left rfl, mul_assoc]
  exact congrArg _ (congrArg _ (prod_congr rfl fun j hj =>
    ite_eq_right (show j ≠ i from fun he => hi (he ▸ hj))))

theorem probe_moment (hi : i ∉ D) (z : ι → Site) :
    moment ν (insert i D) (fun j σ => probe i θ F X j (Cumulant.Model.move (z j) σ)) =
      ∫ σ, (F (Cumulant.Model.move (z i) σ) -
        avg Cumulant.Model.move θ (fun τ => F (Cumulant.Model.move (z i) τ)) σ) *
          ∏ j ∈ D, X j (Cumulant.Model.move (z j) σ) ∂ν.toMeasure := by
  refine integral_congr_ae (.of_forall fun σ => ?_)
  beta_reduce
  rw [prod_insert hi, probe, ite_eq_left rfl, avg_translate]
  exact congrArg _ (prod_congr rfl fun j hj =>
    ite_eq_right (show j ≠ i from fun he => hi (he ▸ hj)))

theorem probe_original (hi : i ∉ D) :
    moment ν (insert i D) (probe i θ F X) =
      ∫ σ, (F σ - avg Cumulant.Model.move θ F σ) * ∏ j ∈ D, X j σ ∂ν.toMeasure := by
  simpa only [Pi.zero_apply, move_zero] using
    probe_moment (ν := ν) (θ := θ) (F := F) (X := X) hi 0

variable {C : Finset (Option ι)} {G : Option ι → SpinConfiguration N → ℝ} {H : Option ι → ℝ}

/-- The same target estimate is valid after arbitrary simultaneous shifts of the centers,
once its projections are separated. -/
theorem probe_stable (hr : IsReflectionPositiveState ν.toMeasure) (hP : P.Fits)
    (hr₁ : 1 ≤ r) (hrl : r ≤ l) (hn : IsFace n) (hi : some i ∉ C) (hC : none ∉ C)
    (hF : Measurable[sites (ball (x i) (radius P l))] F) (hA : ∀ σ, |F σ| ≤ A)
    (hG : Reads C (padded x) (radius P l) G H) :
    Stable ν (insert (some i) C) (padded x) (probe (some i) (kernel P.K P.M r) F G)
      (some i) n ⌈P.gap l⌉₊ (rate P l * ∏ j ∈ insert (some i) C, probeCap (some i) P.K A H j) := by
  intro z hc
  let y := fun j => x j + z (some j)
  have hf : Apart y ∅ ((basic P).gap l) (insert (some i) C) i := by
    refine ⟨n,hn,fun j hji hj => ?_, fun _ => .inl fun _ hv => absurd hv (Set.notMem_empty _)⟩
    have he := hc (some j) hj (fun h => hji (Option.some.inj h)) (by simp)
    refine (Nat.le_ceil (P.gap l)).trans ?_
    exact_mod_cast (show (⌈P.gap l⌉₊ : ℤ) ≤ |n.ht (y i) - n.ht (y j)| from he)
  have hc' : C ⊆ (insert (some i) C).erase (some i) := by rw [erase_insert hi]
  have hm (q) (hq : q ∈ C) : Measurable[sites
      (q.elim (∅ : Set Site) fun j => ball (y j) (radius P l))]
      fun σ => G q (Cumulant.Model.move (z q) σ) := by
    cases q with
    | none => exact absurd hq hC
    | some j => exact sites_translate (z := z (some j)) (hG.field _ hq)
  have h := Cumulant.Model.separate_block hr (basic_fits hP) hr₁ hrl hf hc'
    (sites_translate (z := z (some i)) hF) (fun σ => hA _) hm
      (fun q hq => ⟨hG.nonneg q hq,fun σ => hG.bound q hq _⟩)
  rw [probe_moment hi, probe_cap_eq hi, ← mul_assoc, mul_comm (rate P l)]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
