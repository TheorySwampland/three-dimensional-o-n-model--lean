module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Periodic.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Physical.Small

/-! Lift one intact physical box to a torus. The free upper prices
refer to the same pool of partners as the embedded lower sum.
Only these upper prices incur the factor two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Torus

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open StatisticalMechanics NonGaussian
open PhaseDiagram.Threshold (Side Cube)
open Region (vertex graph place place_mem)
open Jump (tile mem_tile)
open Arrival (four four_nonneg)
open Critical (sub_mem_double_box)
open NonGaussian.Threshold (betaChi_pos)

variable {P : Side} {t L : ℕ} {z : Site} {o : Cube P}
    {q : Cube P → ℝ} {D : Finset Site} {K g b : ℝ}

theorem sample_coord (hL : 12 ≤ L) (u : Site) (hu : u ∈ tile (2*t) z) :
    (Arrival.place (L*t) (-z) u).val = u-z := by
  have ht := Nat.mul_le_mul_right t hL
  have he : u-z ∈ box (L*t) := Critical.Cut.box_subset (by omega) (mem_tile.mp hu)
  have ha : -z+u = u-z := by rw [sub_eq_add_neg,add_comm]
  rw [Arrival.place,dite_eq_left (ha.symm ▸ he)]
  exact ha

theorem lift (hp : 2*(L*t) < P.val) (hL : 12 ≤ L) (hq : Fresh (ball (L*t) (place o z)) q)
    (hrow : 2 * X betaChi (12*t) ≤ K * (D.card:ℝ) * g)
    (hu : ∀ u ∈ tile (2*t) z, ∀ v ∈ tile (2*t) z,
      response (Region.graph P) q (place o u) (place o v) ≤
        2 * spinTwoPoint (XY.freeState betaChi) (v-u))
    (hf : ∀ i ∈ tile t z, ∀ u ∈ tile (2*t) z, ∀ v ∈ tile (2*t) z,
      fourPoint (XY.freeState betaChi) i i v u ≤ K/2*g*b →
        four (Region.graph P) (place o u) (place o v) (place o i) (place o i) q ≤ 2*(K/2*g*b))
    (hD : D ⊆ tile t z) :
    let G := freeGraph betaChi_pos.le (box (L*t))
    let F := Arrival.place (L*t) (-z)
    let W := tile (2*t) z
    Local G 1 D F W K g b →
    (∀ i ∈ D, ∃ V, Spread G 1 D F W (K/2) g b i V ∧ FreeBounds Label.critical (K/2) g b i V) →
    Local (Region.graph P) q D (place o) W K g b := by
  intro G F W h hs
  have he (u : Site) (hu' : u ∈ W) : place (place o z) (F u).val = place o u := by
    rw [show (F u).val = u-z from sample_coord hL u hu', recenter]
  refine ⟨h.one,h.positive,h.double,h.nonempty,h.inside,h.size,?_,?_,?_,?_,?_⟩
  · intro u hu' v hv h'
    apply h.injective hu' hv
    apply (vertex hp (place o z)).injective
    change place (place o z) (F u).val = place (place o z) (F v).val
    rw [he _ hu', he _ hv]
    exact h'
  · intro u hu'
    rw [← he _ hu']
    exact hq.2.2 _ (place_mem hp _ (F u).property)
  · intro u hu' v hv
    have ht := Region.embed hp hq (F u) (F v)
    rw [he _ hu', he _ hv] at ht
    exact (h.lower u hu' v hv).trans ht
  · intro u hu'
    refine le_trans ?_ hrow
    change _ ≤ 2 * ∑ x ∈ box (12*t), spinTwoPoint (XY.freeState betaChi) x
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn (fun v => v-u) (fun _ _ _ _ he' => sub_left_inj.mp he')
      ?_ (hu u hu') (fun _ _ _ => mul_nonneg zero_le_two
        ((Return.Active.band Label.critical).twoPoint_nonneg _))
    refine Finset.image_subset_iff.mpr fun v hv => ?_
    have hu'' := sub_mem_double_box (mem_tile.mp hv) (mem_tile.mp hu')
    rwa [sub_sub_sub_cancel_right,show 2*(3*(2*t)) = 12*t by ring] at hu''
  intro i hi
  obtain ⟨V,hv,hw⟩ := hs i hi
  refine ⟨V,hv.inside,hv.cover,?_,?_,?_⟩
  · intro u hu'
    exact (hu u (hv.inside hu') i (h.inside hi)).trans
      ((mul_le_mul_of_nonneg_left (hw.leg u hu') zero_le_two).trans_eq (by ring))
  · intro u hu' v hv'
    exact (hf i (hD hi) u (hv.inside hu') v (hv.inside hv')
      (hw.upper v hv' u hu')).trans_eq (by ring)
  · refine hv.mass.trans (mul_le_mul (half_le_self h.pos.le) ?_
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => four_nonneg ..) h.pos.le)
    refine Finset.sum_le_sum fun u hu' => Finset.sum_le_sum fun v hv' => ?_
    have ht := embed_four hp hq (F u) (F v) (F i)
    rw [he _ (hv.inside hu'), he _ (hv.inside hv'), he _ (h.inside hi)] at ht
    exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Torus
end
