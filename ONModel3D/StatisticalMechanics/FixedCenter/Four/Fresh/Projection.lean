module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh.Row
import Mathlib.Tactic

/-! The mesh noise integrates out of every fresh base reading. A
single spin retains its prior, and a single center is dominated
by a fixed multiple of its centered complex Gaussian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh

open MeasureTheory Finset
open Four.Stream
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph N V E} {m : ℕ} {Δ C K R : ℝ} {t : E → ℝ}

omit [DecidableEq E] in
theorem refill_first (G : Graph N V E) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (I : Finset E) :
    MeasurePreserving Prod.fst (Fill.refill G m Δ C R I) (Fill.fill G C I) := by
  let η := (Mesh.law m (Index E) Δ).withDensity fun W =>
    ENNReal.ofReal (Clip.normalized Δ R (Fill.indices I) W)
  have hη : IsProbabilityMeasure η := by
    refine ⟨?_⟩
    unfold η
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact Clip.lintegral_normalized _ _ _ _ (by linarith)
  have hm : Measurable fun x : Base N V E => ENNReal.ofReal (Fill.weight G.β C I x.2) :=
    ((Fill.measurable_weight _ _ _).comp measurable_snd).ennreal_ofReal
  have he : Fill.refill G m Δ C R I = (Fill.fill G C I).prod η := by
    unfold η
    rw [Fill.fill, prod_withDensity hm (Clip.continuous_normalized _ _ _ _).measurable.ennreal_ofReal]
    simp only [Fill.refill, Fill.freshWorld, Fill.worldWeight,
      ENNReal.ofReal_mul (Fill.weight_nonneg _ _ _ _)]
  rw [he]
  exact measurePreserving_fst

omit [DecidableEq E] in
theorem fill_eq (G : Graph N V E) (C : ℝ) (I : Finset E) :
    Fill.fill G C I = (LeeYang.prior V N).prod (centers G.β C I) := by
  rw [centers, prod_withDensity_right (Fill.measurable_weight _ _ _).ennreal_ofReal]
  rfl

omit [DecidableEq E] in
theorem spin_preserving (G : Graph N V E) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (I : Finset E) (i : V) :
    MeasurePreserving (fun y => y.1.1 i) (Fill.refill G m Δ C R I) (sphereLaw N) := by
  have h := refill_first G (C := C) hκ I
  rw [fill_eq] at h
  have := centers_probability G.pos hC I
  exact (measurePreserving_eval (fun _ : V => sphereLaw N) i).comp
    (measurePreserving_fst.comp h)

theorem edge_preserving (G : Graph N V E) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (I : Finset E) (e : E) :
    MeasurePreserving (fun y l => y.1.2 (e,l)) (Fill.refill G m Δ C R I) (row G.β C I e) := by
  have h := refill_first G (C := C) hκ I
  rw [fill_eq] at h
  have := centers_probability G.pos hC I
  have : ∀ i, IsProbabilityMeasure (row G.β C I i) := row_probability G.pos hC I
  exact (measurePreserving_eval (row G.β C I) e).comp
    ((rows_preserving G.pos hC I).comp (measurePreserving_snd.comp h))

theorem center_le (G : Graph N V E) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (I : Finset E) (e : E) :
    (Fill.refill G m Δ C R I).map (fun y => y.1.2 (e,true)) ≤
      ENNReal.ofReal (scale G.β) • Normal.gauss G.β 0 := by
  let f (z : Bool → ℂ) := z true
  have hm : Measurable f := measurable_pi_apply _
  have h := Measure.map_mono (row_le G.pos hC I e) hm
  have ht : MeasurePreserving f (Fill.row G.β) (Normal.gauss G.β 0) :=
    measurePreserving_eval (fun _ : Bool => Normal.gauss G.β 0) true
  have hk := edge_preserving G hC hκ I e
  rw [Measure.map_smul _ hm.aemeasurable, ht.map_eq, ← hk.map_eq,
    Measure.map_map hm hk.measurable] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh
end
