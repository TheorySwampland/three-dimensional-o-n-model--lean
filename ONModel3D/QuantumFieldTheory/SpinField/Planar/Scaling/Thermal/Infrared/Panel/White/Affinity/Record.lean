module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Inside
import Mathlib.Tactic.FinCases

/-! The same-temperature bond likelihood gives a reflection record. On the recorded domain the angular energy cancels without a seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity

open StatisticalMechanics PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState connected)
open Stress.Fixed.Gap.Arm.Uncolored hiding spin
open Stress.Fixed.Gap.Arm.Uncolored renaming spin → lattice
open Exclusion.Delete.Single (Grouping grouping)
open XY.Current (internalBonds mem_internal)
open NonGaussian Critical.AxialComparison
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity (spin)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm (Double Bad)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Group (contact)

namespace Table

variable {Λ A U I : Finset Site} {u : BondState A} {q : Site → Site} {z : Site}
variable (β : Length.Band)

private theorem sample_eq (ha : A ⊆ Λ) (a : ↥Λ → Circle) :
    sample Λ (kernel β u) a = kernel β u (Exclusion.Delete.Single.read 1 a) := by
  refine Exclusion.Delete.Single.likelihood_depends _ u ?_
  intro x hx
  change lattice Λ a x = _
  simp only [lattice,Exclusion.Delete.Single.read,Exclusion.Delete.Single.rotate,one_ne_zero,
    ite_false,Ring.Endpoint.spin,fillRegion,dite_eq_left (ha hx)]

private theorem invariant (ha : A ⊆ Λ) (hg : Grouping u 1 I U q z)
    (a : ↥Λ → Circle) (r : ↥Λ → Bool) :
    let W := graphWeight (Angle.start Λ) (Angle.stop Λ)
      (inside (region Λ A) (Angle.start Λ) (Angle.stop Λ) (fun _ => (β:ℝ)))
    let b := flip (hg.lift ha) r a
    sample Λ (kernel β u) b * W b = sample Λ (kernel β u) a * W a := by
  let g : Grouping u 1 ∅ ∅ q z :=
    ⟨hg.common,hg.maps,hg.far,fun _ hx => (Finset.notMem_empty _ hx).elim,
      hg.linked,fun _ hx => (Finset.notMem_empty _ hx).elim⟩
  have hl : Exclusion.Delete.Single.Layout A A ∅ ∅ :=
    ⟨Finset.Subset.refl _,Finset.empty_subset _,Finset.empty_subset _,by simp,
      fun _ he hn => (hn he).elim⟩
  intro W b
  rw [sample_eq β ha,sample_eq β ha]
  have h := g.cancel_angle (J := fun _ => (β:ℝ)) (L := fun _ => (β:ℝ))
    hl ha (fun _ _ => rfl) a r
  simp only [Exclusion.Delete.Single.read,Exclusion.Delete.Single.rotate,one_ne_zero,ite_false] at h ⊢
  exact h

private def chance (b : Bool) (t : ℝ) :=
  if b then 1 - Real.exp (-(2 * (β:ℝ) * max t 0)) else Real.exp (-(2 * (β:ℝ) * max t 0))

private theorem table (o : ↥Λ) (ha : A ⊆ Λ) (u : BondState A) (a : ↥Λ → Circle) :
    sample Λ (kernel β u) a =
      ∏ i, ∏ e, chance β (u i e) (value o a i e.val) := by
  change kernel β u (lattice Λ a) = _
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e _ => ?_
  obtain ⟨hx,hy⟩ := mem_internal.mp e.property
  simp only [Exclusion.Delete.Bond.opening, coord_spin o (ha hx), coord_spin o (ha hy),
    chance, value, sub_sub_cancel]

private theorem swapped (o : ↥Λ) (ha : A ⊆ Λ) (u : BondState A) (a : ↥Λ → Circle) :
    sample Λ (kernel β u) (turn a⁻¹) = sample Λ (kernel β (swap u)) a := by
  rw [table β o ha,table β o ha]
  refine Fintype.prod_equiv (Equiv.swap 0 1) _ _ fun i => ?_
  simp only [value, turn, Pi.div_apply, coord_turn, swap, Equiv.swap_apply_self]
  refine Finset.prod_congr rfl fun e _ => ?_
  fin_cases i <;> simp [coord, XY.re, XY.im]

private theorem vertical_record (ha : A ⊆ Λ) (hi : I ⊆ A) (hne : I.Nonempty)
    (u : BondState A) (h : ¬ Double U I u 1) :
    ∃ (q : ↥Λ → ↥Λ) (i : ↥Λ), i ∈ region Λ A ∧ (∀ j ∈ region Λ U, q j = i) ∧
      IsRecord (region Λ A) (region Λ I) (Angle.start Λ) (Angle.stop Λ)
        (fun _ => β) q (sample Λ (kernel β u)) := by
  obtain ⟨q, z, hg⟩ := grouping (V := U) (hne.mono hi) hi u 1
  let o : ↥Λ := ⟨z, ha hg.common⟩
  refine ⟨hg.lift ha, o, mem_region.mpr hg.common, ?_, ?_, ?_, continuous_sample
    (Exclusion.Delete.Single.continuous_likelihood _ u), sample_depends ha
      (Exclusion.Delete.Single.likelihood_depends _ u),fun a hk j hj => ?_,
    invariant β ha hg⟩
  · intro j hj
    exact Subtype.ext (hg.rim _ (mem_region.mp hj))
  · intro j _
    exact mem_region.mpr (hg.maps _)
  · exact fun _ => Exclusion.Delete.Single.likelihood_nonneg (fun _ => (Length.in_band β.property).1.le) _ _
  rw [sample_eq β ha] at hk
  have hu := contact hg h (mem_region.mp hj)
  have he (e : ↥(internalBonds A)) (h : u 1 e = true) :
      XY.im (a (index o e.val.1)) < 0 ↔ XY.im (a (index o (target e.val))) < 0 := by
    obtain ⟨hx,hy⟩ := mem_internal.mp e.property
    have hv := Exclusion.Delete.Single.positive hk 1 e h
    rw [← index_val o (ha hx),← index_val o (ha hy),
      Exclusion.Delete.Single.vertical,Exclusion.Delete.Single.vertical] at hv
    rcases mul_pos_iff.mp hv with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact iff_of_false (not_lt.mpr hl.le) (not_lt.mpr hr.le)
    exact iff_of_true hl hr
  have heq := Stress.Fixed.Gap.Arm.Band.preserve (P := fun x => XY.im (a (index o x)) < 0) he hu
  rw [show index o j.val = j from Subtype.ext (index_val o j.property)] at heq
  have hi : index o (q j.val) = hg.lift ha j := Subtype.ext (index_val o (ha (hg.maps _)))
  rw [hi] at heq
  simp only [adjustSign,heq]

theorem record (ha : A ⊆ Λ) (hi : I ⊆ A) (hne : I.Nonempty)
    (u : BondState A) (h : ¬ Bad U I u) :
    ∃ (w : Circle) (q : ↥Λ → ↥Λ) (i : ↥Λ),
      i ∈ region Λ A ∧ (∀ j ∈ region Λ U, q j = i) ∧
      IsRecord (region Λ A) (region Λ I) (Angle.start Λ) (Angle.stop Λ)
        (fun _ => β) q (fun a => sample Λ (kernel β u) (spin w a)) := by
  by_cases hv : Double U I u 1
  · have hh : ¬ Double U I u 0 := by
      intro hh
      exact h (fun i => by fin_cases i <;> assumption)
    have h' : ¬ Double U I (swap u) 1 := by
      simpa only [Double, Stress.Fixed.Gap.Arm.connected, swap_vertical] using hh
    obtain ⟨q, i, hi', hq, hr⟩ := vertical_record β ha hi hne (swap u) h'
    refine ⟨quarter, q, i, hi', hq, ?_⟩
    have he : (fun a => sample Λ (kernel β u) (spin quarter a)) =
        sample Λ (kernel β (swap u)) := by
      funext a
      have ht : spin quarter a = turn a⁻¹ := by
        funext j
        simp [spin, turn, div_eq_mul_inv]
      rw [ht, swapped β i ha]
    rw [he]
    exact hr
  obtain ⟨q, i, hi', hq, hr⟩ := vertical_record β ha hi hne u hv
  have hid (a : ↥Λ → Circle) : spin 1 a = a := by
    funext j
    exact one_mul _
  exact ⟨1, q, i, hi', hq, by simpa only [hid] using hr⟩


end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity
end
