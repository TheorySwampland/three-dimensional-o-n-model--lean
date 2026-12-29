module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Soft
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Uniform binary tails for any two bounded planar windows at positive
physical separation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set Metric Real UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

variable {t : ℕ → ℝ} {U : Ultrafilter ℕ} {ω : ℕ → Circle × ℂ} {A B : Set ℂ}

private theorem sample_gap (hA : Window A) (hB : Window B) (hd : Disjoint (closure A) (closure B)) :
    ∃ d : ℝ, 0 < d ∧ ∀ i n, ∀ a ∈ test t ω A i n, ∀ b ∈ test t ω B i n,
      4*(exp (t i)*d) ≤ ‖position (ω i) a - position (ω i) b‖ := by
  have hAB : closure A ⊆ (closure B)ᶜ := fun _ ha hb => Set.disjoint_left.mp hd ha hb
  obtain ⟨δ,hδ,hδB⟩ := hA.bounded.isCompact_closure.exists_cthickening_subset_open
    isClosed_closure.isOpen_compl hAB
  refine ⟨δ/4,by positivity,fun i n a ha b hb => ?_⟩
  let N := exp (t i)
  have hN : 0 < N := exp_pos _
  obtain ⟨z,hz,hza⟩ := (mem_sites (hA.magnify hN).bounded).mp ha
  obtain ⟨w,hw,hwb⟩ := (mem_sites (hB.magnify hN).bounded).mp hb
  have hab : δ < ‖w-z‖ := by
    by_contra! h
    exact hδB (mem_cthickening_of_dist_le w z δ (closure A) (subset_closure hz)
      (by rwa [dist_eq_norm])) (subset_closure hw)
  rw [← hza,← hwb]
  change 4*(N*(δ/4)) ≤ ‖N • z - N • w‖
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hN.le,norm_sub_rev z w]
  exact (show 4*(N*(δ/4)) = N*δ by ring).le.trans (mul_le_mul_of_nonneg_left hab.le hN.le)

theorem soft_pair (ht : Tendsto t U atTop) (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    (hA : Window A) (hB : Window B) (hd : Disjoint (closure A) (closure B)) :
    ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧ ∀ᶠ j in Light.mesh U,
      let ρ := Light.Patch.joint (test t ω A) (test t ω B) j
      Soft ρ (Mutual.product ρ) C p := by
  obtain ⟨d,hd',hgap⟩ := sample_gap (t := t) (ω := ω) hA hB hd
  obtain ⟨K,hK⟩ := size t ω hA
  obtain ⟨L,hL⟩ := size t ω hB
  let k := max 1 (max K L)
  have hk : 0 < k := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨p,C,hp,hC,hm⟩ := collar_moments hk hd'
  obtain ⟨C',hC',htail⟩ := Tail.digit hp hC
  refine ⟨p,C',hp,hC',Light.eventually_mesh.mpr ?_⟩
  filter_upwards [(tendsto_exp_atTop.comp ht).eventually hm] with i hi
  let X := test t ω A i 0
  let Y := test t ω B i 0
  let N := exp (t i)
  have hN : 0 < N := exp_pos _
  have hsize (a) (ha : a ∈ X ∪ Y) : ‖position (ω i) a‖ ≤ k*N := by
    rw [mul_comm]
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (hK i a ha).trans
        (mul_le_mul_of_nonneg_left ((le_max_left K L).trans (le_max_right 1 _)) hN.le)
    exact (hL i a ha).trans
      (mul_le_mul_of_nonneg_left ((le_max_right K L).trans (le_max_right 1 _)) hN.le)
  filter_upwards [hi,Plane.Limit.eventually_layer X,Plane.Limit.eventually_layer Y] with n hn hX hY
  let Z := collar n (ω i) (N*d) X
  let W := collar n (ω i) (N*d) Y
  obtain ⟨hcutX,hcutY,hmX,hmY,hmXY⟩ := hn (ω i) (hω i) X Y hX hY hsize (hgap i n)
  have hpos : 0 < N*d := mul_pos hN hd'
  have hsep : Disjoint (Z ∪ X) (W ∪ Y) := by
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    have h := collars_separated (D := 2*(N*d)) hpos.le (fun a ha b hb =>
      (show 2*(N*d) + 2*(N*d) = 4*(N*d) by ring).symm ▸ hgap i n a ha b hb) ha hb
    rw [sub_self,norm_zero] at h
    linarith only [h,hpos]
  have hXY : Disjoint X Y := hsep.mono Finset.subset_union_right Finset.subset_union_right
  have hZW : Disjoint Z W := hsep.mono Finset.subset_union_left Finset.subset_union_left
  have hcross : Disjoint (X ∪ Y) (Z ∪ W) := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hcutX.left.symm,
      hsep.mono Finset.subset_union_right Finset.subset_union_left⟩,
      Finset.disjoint_union_right.mpr ⟨hsep.symm.mono Finset.subset_union_right Finset.subset_union_left,
        hcutY.left.symm⟩⟩
  filter_upwards [htail hXY hZW hcross hcutX hcutY hmX hmY hmXY] with m hm
  let F (Y' : Finset Sweep.Site) (hY' : Disjoint X Y') :=
    let ρ := Mutual.finiteJoint (Plane.data (Plane.sample n))
      (Plane.block m (Plane.layer n)) (Plane.block_disjoint m hY')
    Soft ρ (Mutual.product ρ) C' p
  have hF (Y') (hY' : Disjoint X Y') (he : Y' = Y) : F Y' hY' := by
    subst Y'
    exact hm
  exact hF _ disjoint_sdiff_self_right (Finset.sdiff_eq_self_of_disjoint hXY.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
