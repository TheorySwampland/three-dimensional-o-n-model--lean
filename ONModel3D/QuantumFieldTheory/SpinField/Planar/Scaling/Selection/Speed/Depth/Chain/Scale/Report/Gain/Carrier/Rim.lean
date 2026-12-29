module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Boundary
import Mathlib.Tactic.Linarith

/-! An exploration started on the outer rim cannot visit the masked
center. Products of the probe scores are needed only in the annulus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Critical NonGaussian MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band

private theorem radius_of_rooted {o : Site} {S : Finset Site} (h : Animal.Rooted o S) :
    ∀ v ∈ insert o S, ‖v-o‖ ≤ 8 * (S.card:ℝ) := by
  induction h with
  | empty => simp
  | @insert v x S _ hv hd ih =>
    by_cases hx : x ∈ S
    · rw [Finset.insert_eq_of_mem hx]
      exact ih
    rw [Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · rw [sub_self,norm_zero]
      positivity
    rcases Finset.mem_insert.mp hu with hx'|hu
    · subst x
      linarith only [norm_sub_le_norm_sub_add_norm_sub u v o,hd,ih v hv]
    · linarith only [ih u (Finset.mem_insert_of_mem hu)]

theorem away {m n : ℕ} (h : m+16 ≤ n) {o : Site} (ho : o ∈ rim n)
    {S : Finset Site} (hs : S.card ≤ depth m n) (hr : Animal.Rooted o S) :
    Disjoint S (box (m+3)) := by
  refine Finset.disjoint_left.mpr ?_
  intro u hu hv
  have hx := mem_box_norm.mp hv
  rw [Nat.cast_add,Nat.cast_ofNat] at hx
  have hy : (↑(n-4):ℝ) < ‖o‖ :=
    lt_of_not_ge (mt mem_box_norm.mpr (Finset.mem_sdiff.mp ho).2)
  rw [Nat.cast_sub (by omega : 4 ≤ n),Nat.cast_ofNat] at hy
  have hz := norm_le_norm_sub_add o u
  rw [norm_sub_rev] at hz
  have ht : 8*(S.card:ℝ)+8+m ≤ n := by
    exact_mod_cast (show 8*S.card+8+m ≤ n by unfold depth at hs; omega)
  have hu' := radius_of_rooted hr _ (Finset.mem_insert_of_mem hu)
  linarith only [hx,hy,hz,ht,hu']

theorem rim_reserve {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {m n : ℕ} {ε C : ℝ} (h : m+16 ≤ n) (hε : 0 < ε) (hc : Probe.Uniform ε C)
    (r : Site → E → ℝ) (hm : ∀ i, Measurable (r i)) (hr : ∀ i x, r i x ∈ Set.Icc 0 1)
    (hp : ∀ S : Finset Site, Disjoint S (box (m+3)) →
      (S : Set Site).Pairwise (fun i j => 64 < ‖i-j‖) →
      (∫ x, ∏ i ∈ S, r i x ∂μ) ≤ ε ^ S.card) :
    ∃ W, Probe.Reserve μ r (rim n) (depth m n) C W := by
  let f := fun i x => if i ∈ box (m+3) then 0 else r i x
  have hf : Probe.Samples μ f ε := by
    refine ⟨fun i => ?_,fun i x => ?_,fun S hs => ?_⟩
    · by_cases h : i ∈ box (m+3) <;> simp only [f,h,ite_true,ite_false]
      · exact measurable_const
      · exact hm i
    · unfold f
      split
      · exact ⟨le_rfl,zero_le_one⟩
      exact hr _ _
    by_cases hd : Disjoint S (box (m+3))
    · refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun x => ?_))) (hp S hd hs)
      exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.disjoint_left.mp hd hi)
    obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp hd
    have he (x) : ∏ j ∈ S, f j x = 0 := Finset.prod_eq_zero hi (ite_eq_left hi')
    simp only [he,integral_zero]
    exact pow_nonneg hε.le _
  obtain ⟨W,hW⟩ := hc hf (rim n) (depth m n)
  refine ⟨W,hW.bounded,hW.nonneg,hW.mean,?_⟩
  intro o ho S hs hroot x
  have hd := away h ho hs hroot
  have he : ∑ i ∈ S, f i x = ∑ i ∈ S, r i x :=
    Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.disjoint_left.mp hd hi)
  rw [← he]
  exact hW.pays o ho S hs hroot x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
