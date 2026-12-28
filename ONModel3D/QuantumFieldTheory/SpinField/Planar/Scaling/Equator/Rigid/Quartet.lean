module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Bound

/-! For each fixed positive quartet the normalized fourth deficit
has a common positive lower bound at all sufficiently fine real
spacings. The mesh threshold is independent of the direction and
the choice of positive field unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter NonGaussian MeasureTheory
open scoped Topology

variable {ν : State} {S : LatticeFamily} {e : SpinSpace 2} {f : Fin 4 → RealTest}

private theorem deficit_direction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (a : Spacing) (he : ‖e‖ = 1) (f : Fin 4 → RealTest) :
    deficit (law ν S z a) e f = deficit (law ν S z a) (EuclideanSpace.single 0 1) f := by
  have hs := (Mesh.input_of_free hν).symmetric
  have hF := lattice_scaled hS z
  have hc : HasFieldLimit atTop (fun _ : ℕ => law ν S z a) (law ν S z a) :=
    ⟨tendsto_const_nhds, fun n g => ⟨integrable_law ν hS z a n g,
      fun _ => integrable_law ν hS z a n g, tendsto_const_nhds⟩⟩
  have h₄ := Ratio.fourthCumulant_eq_component hs (a := fun _ => a)
    (F := fun b σ => (z b).val • S b σ) (z := z)
    (Eventually.of_forall fun _ => congrFun hF.eq_latticeField a) hc 0 he f
  have h₂ (i : Fin 4) :
      (∫ ω, (ω (directionalTest e (f i))) ^ 2 ∂(law ν S z a).toMeasure) =
      ∫ ω, (ω (componentTest 0 (f i))) ^ 2 ∂(law ν S z a).toMeasure := by
    simpa only [mixedMoment, Fin.prod_const] using!
      Ratio.mixedMoment_eq_component hs hF a 0 he (f := fun _ : Fin 2 => f i)
        (g := fun _ => directionalTest e (f i)) (fun _ _ => rfl)
  change fourthCumulant (law ν S z a) e f = _ at h₄
  simp only [deficit, normProduct, h₄, h₂]
  rfl

theorem deficit_unit (ν : State) (hS : IsRawField S) (z w : UnitFn)
    (a : Spacing) (e : SpinSpace 2) (f : Fin 4 → RealTest) :
    deficit (law ν S w a) e f = deficit (law ν S z a) e f := by
  rw [law_change ν hS z w a]
  exact deficit_map_smul _ ⟨_, div_pos (w a).property (z a).property⟩ _ _

private theorem lower (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ht : Current.BoundedTwist) (hf : IsQuartet f) :
    ∃ ε > (0 : ℝ), ∀ᶠ a in atBot,
      ε ≤ deficit (law ν S (probeUnit ν S plateau) a) (EuclideanSpace.single 0 1) f := by
  let v : SpinSpace 2 := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := (PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one
  let z := probeUnit ν S plateau
  obtain ⟨s, hs⟩ := (atBot : Filter Spacing).exists_seq_tendsto
  have hz : Vanishing s := tendsto_spacing_zero.comp hs
  by_contra hn
  have bad (j : ℕ) : ∃ a : Spacing, a ≤ s j ∧ deficit (law ν S z a) v f < (s j).val := by
    by_contra! h
    exact hn ⟨_, (s j).property, eventually_atBot.mpr ⟨s j, h⟩⟩
  choose a ha hbad using bad
  have hu : Vanishing a := squeeze_zero (fun j => (a j).property.le) ha hz
  obtain ⟨k, Q, hk, hl, hd, _⟩ := probe_extract hν hS plateau_ne_zero hu
  have hQ : Q ∈ clusterLaws ν S plateau := ⟨a ∘ k, hu.subseq hk, hl.1⟩
  have hp : 0 < normProduct Q v f :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hd.2 0 (f i) (hf i).1)
  have hneg := (strict_of_twist hν hS plateau_ne_zero ht hQ).2 v hv f hf
  have hpos : 0 < deficit Q v f := div_pos (neg_pos.mpr hneg) hp
  exact hpos.not_ge (le_of_tendsto_of_tendsto (Ratio.tendsto_deficit hl hp)
    (hz.subseq hk) (Eventually.of_forall fun i => (hbad (k i)).le))

theorem quartet (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ht : Current.BoundedTwist) (hf : IsQuartet f) :
    ∃ ε > (0 : ℝ), ∀ᶠ a in atBot, ∀ (w : UnitFn) (e : SpinSpace 2), ‖e‖ = 1 →
      0 < normProduct (law ν S w a) e f ∧ deficit (law ν S w a) e f ∈ Set.Icc ε 3 := by
  let h := Mesh.input_of_free hν
  let z := varianceUnit ν h.positive.twoPoint_nonneg
  let v : SpinSpace 2 := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := (PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one
  obtain ⟨ε, hε, hl⟩ := lower hν hS ht hf
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hl] with a ha w e he
  have hb : deficit (law ν S w a) e f ∈ Set.Icc ε 3 := by
    rw [deficit_direction hν hS w a he]
    constructor
    · rw [deficit_unit ν hS (probeUnit ν S plateau) w]
      exact ha
    · rw [deficit_unit ν hS z w]
      exact Ratio.neg_div_le_three (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Ratio.neg_fourthCumulant_le h.symmetric h.positive (lattice_scaled hS z) a hv hf)
  refine ⟨lt_of_le_of_ne (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) ?_, hb⟩
  intro hzero
  have hh := hε.trans_le hb.1
  rw [deficit, ← hzero, div_zero] at hh
  exact lt_irrefl _ hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
