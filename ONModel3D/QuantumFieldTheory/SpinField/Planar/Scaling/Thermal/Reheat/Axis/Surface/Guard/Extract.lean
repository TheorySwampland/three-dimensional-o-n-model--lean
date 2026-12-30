module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Range
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import Mathlib.Tactic.Positivity

/-! Every vanishing thermal mesh below the inverse mass admits a
subsequence in axial units. The limiting model and all the field
moments are taken on this same subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open Length (Band input)
open scoped Topology

variable {S : LatticeFamily} {b : ℕ → Band} {a : ℕ → Spacing} {η c C : ℝ}

def unit (β : Band) (v : Spacing) : Spacing :=
  ⟨(Real.sqrt (axial (XY.freeState β) (meshRadius v)))⁻¹,
    inv_pos.mpr (Real.sqrt_pos.mpr (free_axial_pos (Length.in_band β.property).1 _))⟩

theorem unit_sq (β : Band) (v : Spacing) :
    (unit β v).val ^ 2 * axial (XY.freeState β) (meshRadius v) = 1 := by
  have ha := free_axial_pos (Length.in_band β.property).1 (meshRadius v)
  dsimp only [unit]
  rw [inv_pow,Real.sq_sqrt ha.le,inv_mul_cancel₀ ha.ne']

theorem extract (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (ha : Vanishing a) (hm : Tendsto (fun i => (a i).val⁻¹ * m (b i)) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (P : FieldLaw 2), StrictMono k ∧ Reheat.Realization S (b ∘ k) (a ∘ k)
      (fun i => unit (b (k i)) (a (k i))) P := by
  obtain ⟨N,d,_,hd,hden⟩ := hg.density hη hc
  let w (i : ℕ) := varianceUnit _ (input (b i)).positive.twoPoint_nonneg
  let z (i : ℕ) := unit (b i) (a i)
  have hbound : BoxBound (fun i => XY.freeState (b i)) a (fun i _ => z i) (1/d) := by
    refine box_bound_of_density ha (.of_forall fun i => input (b i)) hd ?_
      (.of_forall fun i => (unit_sq (b i) (a i)).le)
    filter_upwards [Tendsto.eventually_le_const zero_lt_one ha,
      hm.eventually_le_const zero_lt_one,(meshRadius_tendsto ha).eventually_ge_atTop N]
      with i hi h₁ h₂
    apply hden _ (b i).property _ h₂
    rw [meshRadius_eq_floor hi]
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr (a i).property.le))
      (m_nonneg (Length.in_band (b i).property))).trans h₁
  let ratio (i : ℕ) := (z i).val / (w i (a i)).val
  have hratio : ∀ᶠ i in atTop, ratio i ∈ Set.Icc 0 (Real.sqrt (1/d)) := by
    filter_upwards [hbound] with i hi
    refine ⟨(div_pos (z i).property (w i (a i)).property).le,Real.le_sqrt_of_sq_le ?_⟩
    unfold ratio
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos (w i (a i)).property)]
    obtain ⟨_,hi⟩ := hi
    exact hi
  obtain ⟨k,Q,hk,hq⟩ := box_subseq hS (fun i => input (b i)) a
  obtain ⟨r,_,l,hl,ht⟩ := isCompact_Icc.tendsto_subseq' (hk.tendsto_atTop.eventually hratio).frequently
  let j := k ∘ l
  have hj : StrictMono j := hk.comp hl
  refine ⟨j,Q.map (fun ω => r • ω),hj,ha.subseq hj,hm.comp hj.tendsto_atTop,
    tendsto_const_nhds.congr fun _ => (unit_sq _ _).symm,?_⟩
  have hlim : HasFieldLimit atTop
      (fun i => law (XY.freeState (b (j i))) S (w (j i)) (a (j i))) Q := by
    refine ⟨hq.1.comp hl.tendsto_atTop,fun n f => ?_⟩
    obtain ⟨hf,hi,h⟩ := hq.2 n f
    exact ⟨hf,fun i => hi (l i),h.comp hl.tendsto_atTop⟩
  have he (i : ℕ) := law_change (XY.freeState (b (j i))) hS (w (j i)) (fun _ => z (j i)) (a (j i))
  change HasFieldLimit atTop
    (fun i => law (XY.freeState (b (j i))) S (fun _ => z (j i)) (a (j i))) _
  simp_rw [he]
  exact fieldLimit_map_smul hlim ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
end
