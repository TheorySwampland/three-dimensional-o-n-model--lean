module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Shift

/-! A single family of escaping shells for all local modifications.
For the diagonal estimate it suffices that the shell carries a fixed
fraction of the mass of the doubled box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
open Critical (slidingConstant slidingConstant_pos)
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β]

structure Shells (G : Site → ℝ) where
  s : ℕ → Finset Site
  pos : ∀ x, 0 < G x
  mass : ∀ n, 0 < ∑ x ∈ s n, G x
  escape : ∀ p : Site → Prop, (∀ᶠ x in cofinite, p x) → ∀ᶠ n in atTop, ∀ x ∈ s n, p x
  bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ n, ∀ z ∈ s n,
    ∑ x ∈ s n, G (x-z) ≤ A * ∑ x ∈ s n, G x

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem translated (hν : IsFreeBoundaryState β ν)
    {r : ℕ} (hr : 0 < r) {s : Finset Site} (hs : s ⊆ box r) {z : Site} (hz : z ∈ s) :
    ∑ x ∈ s, twoPoint ν (x-z) ≤ 4 * slidingConstant * boxSum ν r := by
  have hu : ∑ x ∈ s, twoPoint ν (x-z) ≤ boxSum ν (2*r) := by
    refine Finset.sum_le_sum_of_injOn (fun x => x-z)
      (fun _ _ _ _ h => sub_left_injective h) ?_ (fun _ _ => le_rfl)
      (fun x _ _ => twoPoint_nonneg hν _)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [Critical.mem_box_norm,Nat.cast_mul,Nat.cast_two,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (Critical.mem_box_norm.mp (hs hx))
      (Critical.mem_box_norm.mp (hs hz)))
  have h := boxSum_scale hν hr (show r ≤ 2*r by omega)
  rw [div_le_iff₀ (by positivity),Nat.cast_mul,Nat.cast_two] at h
  exact hu.trans (h.trans_eq (by field_simp; ring))

theorem exists_shells (hν : IsFreeBoundaryState β ν) :
    Nonempty (Shells (twoPoint ν)) := by
  obtain ⟨j,hj,hr⟩ := exists_seq_forall_of_frequently
    ((frequently_record hν (by norm_num : (5:ℝ)/6 < 1)).and_eventually (eventually_ge_atTop 3))
  let k := fun n => j n - 3
  let a := fun n => 2 * 2^(k n)
  let b := fun n => 8 * 2^(k n)
  let s := fun n => box (b n) \ box (a n)
  have hm (n : ℕ) : boxSum ν (b n) ≤ 2 * ∑ x ∈ s n, twoPoint ν x := by
    have hjn : k n + 3 = j n := Nat.sub_add_cancel (hr n).2
    have hx : boxSum ν (a n) ≤ boxSum ν (b n) / 2 :=
      boxSum_quarter_le_half hν (j := k n) (hjn.symm ▸ (hr n).1)
    have he := Finset.sum_sdiff (f := twoPoint ν)
      (Critical.Cut.box_subset (show a n ≤ b n by unfold a b; omega))
    change ∑ x ∈ s n, twoPoint ν x + boxSum ν (a n) = boxSum ν (b n) at he
    linarith only [hx,he]
  refine ⟨s,twoPoint_pos hν,fun n => by linarith only [hm n,boxSum_pos hν (b n)],?_,?_⟩
  · intro p hp
    have hc : {x | p x}ᶜ.Finite := hp
    have ha : Tendsto a atTop atTop := by
      refine tendsto_atTop.mpr fun m => ?_
      filter_upwards [hj.eventually (eventually_ge_atTop (m+3))] with n hn
      have ht := Nat.lt_two_pow_self (n := k n)
      unfold a k at *
      omega
    filter_upwards [ha.eventually (StatisticalMechanics.eventually_subset_box hc.toFinset)] with n hn
    intro x hx
    exact Classical.byContradiction fun h => (Finset.mem_sdiff.mp hx).2 (hn (hc.mem_toFinset.mpr h))
  · refine ⟨8 * slidingConstant, mul_nonneg (by norm_num) slidingConstant_pos.le,?_⟩
    intro n z hz
    refine (translated hν (r := b n) (by unfold b; positivity) Finset.sdiff_subset hz).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hm n) slidingConstant_pos.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
