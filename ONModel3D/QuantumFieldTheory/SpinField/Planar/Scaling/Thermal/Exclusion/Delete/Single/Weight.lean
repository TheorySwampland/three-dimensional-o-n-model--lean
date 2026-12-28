module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Record

/-! A full two-colour table is kept fixed while a transverse sign is
tested on all crossing components. At any sign discontinuity on a
crossing, the table itself has probability zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap
open Arm (BondState connected)
open XY.Current (internalBonds mem_internal)
open Colour (Leg)
open Filter
open scoped Topology Classical

variable {A U V : Finset Site} {J : LatticeBond → ℝ} {w : BondState A}
  {σ τ : SpinConfiguration 2} {i : Fin 2} {k : Leg} {x y : Site}

def likelihood (J : LatticeBond → ℝ) (w : BondState A) (σ : SpinConfiguration 2) : ℝ :=
  ∏ i, ∏ e, if w i e then Bond.opening J i e.val σ else 1 - Bond.opening J i e.val σ

theorem likelihood_nonneg (hJ : 0 ≤ J) (w : BondState A) (σ : SpinConfiguration 2) :
    0 ≤ likelihood J w σ :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
    ite_nonneg (Bond.opening_mem J hJ _ _ _).1 (sub_nonneg.mpr (Bond.opening_mem J hJ _ _ _).2)

theorem continuous_likelihood (J : LatticeBond → ℝ) (w : BondState A) :
    Continuous (likelihood J w) := by
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun e _ => ?_
  cases h : w i e
  · exact continuous_const.sub (Bond.continuous_opening _ _ _)
  · exact Bond.continuous_opening _ _ _

theorem likelihood_depends (J : LatticeBond → ℝ) (w : BondState A) :
    DependsOn (likelihood J w) (A : Set Site) := by
  intro σ τ h
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e _ => ?_
  obtain ⟨hx, hy⟩ := mem_internal.mp e.property
  simp only [Bond.opening, h _ hx, h _ hy]

theorem positive (hw : likelihood J w σ ≠ 0) (i : Fin 2) (e : ↥(internalBonds A))
    (he : w i e = true) : 0 < (σ e.val.1).val i * (σ (target e.val)).val i := by
  have h := Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hw i
    (Finset.mem_univ _)) e (Finset.mem_univ _)
  by_contra! hn
  exact h (by simp [he, Bond.opening, max_eq_right hn])

theorem linked_sign (hw : likelihood J w σ ≠ 0) (h : connected w k.1 x y) :
    Bond.signed k x σ ↔ Bond.signed k y σ := by
  refine Arm.Band.preserve (P := fun z => Bond.signed k z σ) (fun e he => ?_) h
  rcases mul_pos_iff.mp (positive hw k.1 e he) with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · unfold Bond.signed
    split
    · exact iff_of_true hu hv
    · exact iff_of_false hu.not_gt hv.not_gt
  · unfold Bond.signed
    split
    · exact iff_of_false hu.not_gt hv.not_gt
    · exact iff_of_true hu hv

theorem linked_ne_zero (hw : likelihood J w σ ≠ 0) (h : connected w i x y)
    (hne : x ≠ y) : (σ x).val i ≠ 0 := by
  intro hz
  have hs (e : ↥(internalBonds A)) (he : w i e = true) :
      e.val.1 = x ↔ target e.val = x := by
    have hp := positive hw i e he
    constructor
    · intro hx
      rw [hx, hz, zero_mul] at hp
      exact hp.false.elim
    · intro hy
      rw [hy, hz, mul_zero] at hp
      exact hp.false.elim
  exact hne ((Arm.Band.preserve (P := fun z => z = x) hs h).mp rfl).symm

open Classical in
/-- Sites on the front rim of components reaching the opposite rim. -/
def contacts (w : BondState A) (i : Fin 2) (U V : Finset Site) : Finset Site :=
  U.filter fun x => ∃ y ∈ V, connected w i x y

theorem mem_contacts : x ∈ contacts w i U V ↔ x ∈ U ∧ ∃ y ∈ V, connected w i x y :=
  Finset.mem_filter

theorem contact_ne_zero (hd : Disjoint U V) (hw : likelihood J w σ ≠ 0)
    (hx : x ∈ contacts w i U V) : (σ x).val i ≠ 0 := by
  obtain ⟨hu, y, hv, hxy⟩ := mem_contacts.mp hx
  exact linked_ne_zero hw hxy (fun h => Finset.disjoint_left.mp hd (h ▸ hu) hv)

def Absent (w : BondState A) (k : Leg) (U V : Finset Site) (σ : SpinConfiguration 2) : Prop :=
  ∀ x ∈ contacts w k.1 U V, ¬ Bond.signed k x σ

open Classical in
def portion (J : LatticeBond → ℝ) (w : BondState A) (k : Leg) (U V : Finset Site)
    (σ : SpinConfiguration 2) : ℝ :=
  if Absent w k U V σ then likelihood J w σ else 0

theorem portion_nonneg (hJ : 0 ≤ J) (w : BondState A) (k : Leg) (U V : Finset Site)
    (σ : SpinConfiguration 2) : 0 ≤ portion J w k U V σ :=
  ite_nonneg (likelihood_nonneg hJ w σ) le_rfl

theorem portion_swap (J : LatticeBond → ℝ) (w : BondState A) (k : Leg) (U V : Finset Site)
    (σ : SpinConfiguration 2) : portion J w k U V σ = portion J w k V U σ := by
  by_cases hw : likelihood J w σ = 0
  · simp [portion, hw]
  have hf {P Q : Finset Site} (h : Absent w k P Q σ) : Absent w k Q P σ := by
    intro x hx hs
    obtain ⟨hu, y, hv, hxy⟩ := mem_contacts.mp hx
    exact h y (mem_contacts.mpr ⟨hv, x, hu, Arm.Band.symm hxy⟩) ((linked_sign hw hxy).mp hs)
  by_cases h : Absent w k U V σ
  · simp only [portion, ite_eq_left h, ite_eq_left (hf h)]
  · have h' : ¬ Absent w k V U σ := mt hf h
    simp only [portion, ite_eq_right h, ite_eq_right h']

theorem continuous_portion (hd : Disjoint U V) (hJ : 0 ≤ J) (w : BondState A) (k : Leg) :
    Continuous (portion J w k U V) := by
  classical
  refine continuous_iff_continuousAt.mpr fun σ => ?_
  have ht := (continuous_likelihood J w).tendsto σ
  by_cases hw : likelihood J w σ = 0
  · rw [ContinuousAt, show portion J w k U V σ = 0 by simp [portion, hw]]
    rw [hw] at ht
    exact squeeze_zero (portion_nonneg hJ w k U V)
      (fun τ => by unfold portion; split; exact le_rfl; exact likelihood_nonneg hJ w τ) ht
  have he : ∀ᶠ τ in 𝓝 σ, Absent w k U V τ ↔ Absent w k U V σ := by
    have hu (x) (hx : x ∈ contacts w k.1 U V) :
        ∀ᶠ τ in 𝓝 σ, Bond.signed k x τ ↔ Bond.signed k x σ := by
      have hc : Continuous (fun τ : SpinConfiguration 2 => (τ x).val k.1) := by fun_prop
      rcases lt_or_gt_of_ne (contact_ne_zero hd hw hx) with h | h
      · filter_upwards [(hc.tendsto σ).eventually_lt_const h] with τ hτ
        unfold Bond.signed
        split
        · exact iff_of_false hτ.not_gt h.not_gt
        · exact iff_of_true hτ h
      · filter_upwards [(hc.tendsto σ).eventually_const_lt h] with τ hτ
        unfold Bond.signed
        split
        · exact iff_of_true hτ h
        · exact iff_of_false hτ.not_gt h.not_gt
    filter_upwards [(eventually_all_finset _).mpr hu] with τ hτ
    exact forall_congr' fun x => forall_congr' fun hx => not_congr (hτ x hx)
  by_cases hs : Absent w k U V σ
  · rw [ContinuousAt, portion, ite_eq_left hs]
    exact ht.congr' (he.mono fun τ h => (ite_eq_left (h.mpr hs)).symm)
  · rw [ContinuousAt, portion, ite_eq_right hs]
    exact tendsto_const_nhds.congr' (he.mono fun τ h => (ite_eq_right (mt h.mp hs)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
