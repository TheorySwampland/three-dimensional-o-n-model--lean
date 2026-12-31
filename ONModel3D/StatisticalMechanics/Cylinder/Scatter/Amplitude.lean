module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Family
public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Clip

/-! Excluding a weak half of a candidate family. All its sites are in
the same injective chart. This lets the sparse test pay the cost of
enumerating the families and their subfamilies before a path is chosen. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Scatter

open MeasureTheory PhaseDiagram Posterior
open Stiffness.Frozen (sparseRate sparseRate_pos weak_le)

variable {N : ℕ+} {T : Type} [AddCommGroup T]

def Strong (v : Spin N) (x : T) (p : Site →+ T) (r k : ℕ) (A : Finset (Finset Site))
    (δ : ℝ) (σ : T → Spin N) : Prop :=
  ∀ C ∈ A, ∀ B ⊆ C, k ≤ 2*B.card → ∃ c ∈ B,
    ∀ z ∈ move c (box r), δ ≤ amplitude v σ (place x p z)

theorem measurable_strong [Fintype T] (v : Spin N) (x : T) (p : Site →+ T) (r k : ℕ)
    (A : Finset (Finset Site)) (δ : ℝ) : MeasurableSet {σ | Strong v x p r k A δ σ} := by
  let G (C : Finset Site) := C.powerset.filter fun B => k ≤ 2*B.card
  have he : {σ | Strong v x p r k A δ σ} =
      ⋂ C ∈ A, ⋂ B ∈ G C, ⋃ c ∈ B, ⋂ z ∈ move c (box r),
        {σ | δ ≤ amplitude v σ (place x p z)} := by
    ext σ
    simp only [Set.mem_ofPred_eq,Strong,Set.mem_iInter,Set.mem_iUnion,G,
      Finset.mem_filter,Finset.mem_powerset,and_imp,exists_prop]
  rw [he]
  refine Finset.measurableSet_biInter _ fun C _ => Finset.measurableSet_biInter _ fun B _ =>
    Finset.measurableSet_biUnion _ fun c _ => Finset.measurableSet_biInter _ fun z _ => ?_
  exact measurableSet_le measurable_const (continuous_amplitude v _).measurable

theorem amplitude_bound (N : ℕ+) (β : ℝ) (r : ℕ) :
    ∃ δ > (0:ℝ), ∀ (v : Spin N) {T : Type} [AddCommGroup T] [Fintype T]
      (x : T) (p : Site →+ T) {h : ℝ}, |h| ≤ 1 → ∀ {R k A}, Family r R k A →
        Set.InjOn p (box (3*R) : Set Site) →
        (Ghost.law N β p h).real {σ | ¬ Strong v x p r k A δ σ} ≤ Real.exp (-(k:ℝ)) := by
  obtain ⟨δ,hδ,hs⟩ := sparse N β (sparseRate_pos r)
  refine ⟨δ,hδ,?_⟩
  intro v T _ _ x p h hh R k A hf hi
  have hj : Set.InjOn (place x p) (box (3*R) : Set Site) :=
    fun _ hu _ hv he => hi hu hv (add_left_cancel he)
  have hw := weak_le (hs v p hh hj) hf.count
    (fun C hC => ⟨(hf.good C hC).1,(hf.good C hC).2.1⟩)
  refine (measureReal_mono ?_).trans hw
  intro σ hσ
  change ¬ Strong v x p r k A δ σ at hσ
  unfold Strong at hσ
  push Not at hσ
  obtain ⟨C,hC,B,hB,hk,hbad⟩ := hσ
  refine ⟨C,hC,B,hB,hk,fun c hc => ?_⟩
  obtain ⟨z,hz,hz'⟩ := hbad c hc
  have hin := hf.inside C hC (Finset.mem_biUnion.mpr ⟨c,hB hc,hz⟩)
  exact ⟨z,hz,by simpa only [clipped,ite_eq_left hin] using hz'⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Scatter
