module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Parameter
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Radial
import Mathlib.Tactic

/-! The reference measure cost of the local change depends only on
the numbers of modified original sites and edges. The central
translations contribute no additional factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate

open MeasureTheory Finset
open Four.Normal (radial)
open scoped ENNReal

open Four.Stream (Graph Profile Positive Center Branch)

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {X : Finset V} {Y : Finset E} {s L : ℝ} {p : Profile N V E}

omit [DecidableEq V] [DecidableEq E] in
theorem measurableSet_good (s L : ℝ) (Y : Finset E) :
    MeasurableSet {p : Profile N V E | Good s L Y p} := by
  simp only [Good, Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter
  · exact Y.finite_toSet.measurableSet_biInter fun e _ =>
      MeasurableSet.iInter fun l => measurableSet_le (by fun_prop) measurable_const
  exact Y.finite_toSet.measurableSet_biInter fun e _ =>
    MeasurableSet.iInter fun o => MeasurableSet.iInter fun l =>
      measurableSet_le (by fun_prop) measurable_const

theorem measurable_shift (L : ℝ) (Y : Finset E) : Measurable (shift L Y) :=
  measurable_pi_iff.mpr fun j => (measurable_pi_apply j).add_const _

theorem measurable_change (G : Graph N V E) (s L : ℝ) (X : Finset V) (Y : Finset E) :
    Measurable (change G s L X Y) :=
  (((Raise.measurable_patch G.axes _ X).prodMap (measurable_shift L Y)).prodMap
    (measurable_leaves _ _ _))

variable [Fintype V] [Fintype E]

theorem map_center (hL : 4 ≤ L) (Y : Finset E) :
    (Measure.pi fun _ : Center E => radial).map (shift L Y) ≤ Measure.pi fun _ : Center E => radial :=
  map_shift_pi (d := fun j : Center E => if j.1 ∈ Y then L⁻¹ else 0)
    fun _ => by split_ifs; exacts [(inv_cutoff hL).1.le, le_rfl]

theorem map_change (G : Graph N V E) (hs : 0 < s) (hL : 4 ≤ L) (X : Finset V) (Y : Finset E) :
    (Stream.radial N V E).map (change G s L X Y) ≤
      (ENNReal.ofReal (Raise.constant N) ^ X.card * (2 : ℝ≥0∞) ^ (4 * Y.card)) •
        Stream.radial N V E := by
  let D := (Y ×ˢ (univ : Finset Bool)) ×ˢ (univ : Finset Bool)
  have hcard : D.card = 4 * Y.card := by simp [D]; ring
  have hδ : 0 ≤ s / L := div_nonneg hs.le (cutoff_pos hL).le
  obtain ⟨hρ, hρ'⟩ := lift_range hL
  have h := Measure.prod_mono
    (Measure.prod_mono (Raise.map_patch_le G.axes hρ hρ' X) (map_center hL Y))
    (map_leaves hδ (inv_cutoff hL).1.le D)
  rw [Measure.map_prod_map _ _ (Raise.measurable_patch _ _ _) (measurable_shift _ _),
    Measure.map_prod_map _ _ ((Raise.measurable_patch _ _ _).prodMap (measurable_shift _ _))
      (measurable_leaves _ _ _), Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, hcard] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate
end
