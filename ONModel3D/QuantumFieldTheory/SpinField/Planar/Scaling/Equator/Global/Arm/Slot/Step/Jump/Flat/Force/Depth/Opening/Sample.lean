module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Depth.Opening.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Sample
import Mathlib.Tactic.Linarith

/-! Apply the three panel tests at the long scale with relative width
`κ/(M+1)`. The endpoints continue to be measured at scale `κ*r`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth.Opening

open MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)

open Slot (charge)
open Force.Opening (ready paired budget loss sample)


variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {M r κ c d : ℝ} {V : Set ℂ}

theorem sample_bound (hM : 1 ≤ M) (h : Box S Λ R) (hc : 0 ≤ c) (hk : 0 < κ) (hu : κ ≤ 1/1024)
    (hr : 0 < r) (hd : d ≤ κ*r/4) (ha : Window.Pulse.Tube.Box.Bound Λ R ω c d)
    (hv : Sweep.Window V) (hf : V ⊆ {z : ℂ | r < z.re ∨ z.im < -(M+1)*r}) :
    cmi S (sites ω (square M r)) (sites ω (base M r)) (sites ω V) ≤
      budget c (κ/(M+1)) + loss S (sites ω (base M r)) (sites ω (record M r (κ*r)))
        (sites ω (square M r ∪ V)) + (budget c (κ/(M+1)) + budget c (κ/(M+1))) := by
  let s := κ*r
  have hs : 0 < s := mul_pos hk hr
  have hl : s ≤ r/1024 := by linarith only [mul_le_mul_of_nonneg_right hu hr.le]
  have hm₀ := mul_le_mul_of_nonneg_right hM hr.le
  have hp : 0 < M+1 := by linarith
  have hk' := div_pos hk hp
  have hr' := mul_pos hp hr
  have heq : κ/(M+1) * ((M+1)*r) = κ*r := by
    rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']
  have hdr : d ≤ κ/(M+1) * ((M+1)*r)/4 := by rw [heq]; exact hd
  have hw := window_base M r
  have hx := window_square M r
  have hi := window_inner M r s
  have ho := window_outer M r s
  have he := window_record M r s
  have hb := window_tip M r s
  have ht := window_trunk M r s
  have htip : V ∪ square M r ⊆ (left M r s ∪ upper r s)ᶜ := by
    intro z hz hm
    rcases hz with h|h
    · rcases hf h with ha|ha <;> rcases hm with ⟨hh,hg⟩|⟨hh,hg⟩ <;>
        linarith only [ha,abs_lt.mp hh,hg,hl,hr,hm₀]
    rcases hm with ⟨hh,hg⟩|⟨hh,hg⟩ <;>
      linarith only [h.2.1,h.2.2.1,abs_lt.mp hh,hl,hr,hm₀]
  have h₁ : Disjoint (inner M r s) (outer M r s) := by
    refine Set.disjoint_left.mpr fun z ha hb => ?_
    rcases hb.2 with hh|hh <;> linarith only [ha.2.1,ha.2.2,hh,hs]
  have h₂ : Disjoint (square M r) (base M r) :=
    Set.disjoint_left.mpr fun _ ha hb => ha.2.1.not_ge hb.1
  have h₃ : Disjoint V (base M r) := by
    refine Set.disjoint_left.mpr fun z hz hw' => ?_
    exact (hf hz).elim (fun hh => hw'.2.1.not_ge hh.le) fun hh => hw'.2.2.1.not_ge hh.le
  have h₄ : Disjoint (square M r ∪ inner M r s) (V ∪ outer M r s) := by
    have h₀ : Disjoint (square M r) V := Set.disjoint_left.mpr fun _ hz hv =>
      (hf hv).elim (fun hh => by linarith only [hr,hz.2.1,hh])
        (fun hh => by linarith only [hr,hz.2.2.1,hh,hm₀])
    exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr
      ⟨h₀,h₂.mono_right Set.inter_subset_left⟩,
      Set.disjoint_union_right.mpr ⟨h₃.symm.mono_left Set.inter_subset_left,h₁⟩⟩
  have h₅ : tip M r s ∪ trunk M r s = slit M r s :=
    by ext; simp only [trunk,tip,Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]; tauto
  have hd' := sites_disjoint (hx.union hi) (hv.union ho) h₄ ω
  rw [sites_union hx.bounded hi.bounded,sites_union hv.bounded ho.bounded] at hd'
  have hg : sites ω (tip M r s) ∪ sites ω (trunk M r s) = sites ω (slit M r s) := by
    rw [← sites_union hb.bounded ht.bounded,h₅]
  have hj : sites ω (slit M r s) ⊆ sites ω (base M r) :=
    sites_mono hw.bounded Set.sdiff_subset ω
  rw [sites_union hx.bounded hv.bounded]
  refine sample h (K := sites ω (inner M r s)) (J := sites ω (outer M r s))
    (sites_mono hw.bounded Set.inter_subset_left ω)
    (sites_mono hw.bounded Set.inter_subset_left ω) (sites_disjoint hi ho h₁ ω)
    (sites_disjoint hx hw h₂ ω) (sites_disjoint hv hw h₃ ω) hd'
    (sites_mono hw.bounded (record_subset M r s) ω)
    (sites_disjoint hb ht (Set.disjoint_left.mpr fun _ ha hb => hb.2 ha) ω) (hg.le.trans hj)
    (by
      rw [hg]
      exact sites_disjoint he (window_slit M r s)
        (Set.disjoint_left.mpr fun _ ha hb => ha.1.2 hb) ω) ?_ ?_ ?_
  · have hye : base M r \ slit M r s = inner M r s ∪ outer M r s := by
      unfold slit inner outer
      grind
    rw [hg,← sites_sdiff hw.bounded (window_slit M r s).bounded,hye,
      sites_union hi.bounded ho.bounded]
  · obtain ⟨hw',_,_,_⟩ := fit hM hr hs hl
    refine paired h (ready hc hk' hr' hdr h ha hw' hw') hd' ?_ ?_ rfl
    · rw [← sites_union hx.bounded hi.bounded]
      exact fun _ h => retained hr hl ((mem_sites (hx.union hi).bounded).mp h)
    rw [← sites_union hv.bounded ho.bounded,heq]
    exact fun _ h => apart hr hs hl hf ((mem_sites (hv.union ho).bounded).mp h)
  obtain ⟨_,h₁',h₂',h₃'⟩ := fit hM hr hs hl
  filter_upwards [ready hc hk' hr' hdr h ha h₁' h₂',ready hc hk' hr' hdr h ha h₃' h₃',
    h.grow.eventually_ge_atTop (sites ω (base M r) ∪ (sites ω (square M r) ∪ sites ω V))]
    with n hn hp hL
  have hu' : sites ω (base M r) ⊆ Λ n := Finset.subset_union_left.trans hL
  have he₁ := sites_mono hw.bounded (record_subset M r s) ω
  have he₂ := sites_disjoint he (window_slit M r s)
    (Set.disjoint_left.mpr fun _ ha hb => ha.1.2 hb) ω
  have hB : sites ω (tip M r s) ⊆ sites ω (slit M r s) :=
    sites_mono (window_slit M r s).bounded Set.inter_subset_left ω
  have hT : sites ω (trunk M r s) ⊆ sites ω (slit M r s) :=
    sites_mono (window_slit M r s).bounded Set.sdiff_subset ω
  have hZ : sites ω (record M r s) ⊆ Λ n := he₁.trans hu'
  have hZ' : sites ω (slit M r s) ⊆ Λ n \ sites ω (record M r s) :=
    Finset.subset_sdiff.mpr ⟨hj.trans hu',he₂.symm⟩
  refine ⟨hn hZ (hB.trans hZ') (Finset.sdiff_subset.trans
    (Finset.sdiff_subset_sdiff (show sites ω (base M r) ∪ (sites ω (square M r) ∪ sites ω V) ⊆ Λ n
      from hL) (Finset.Subset.rfl))) ?_ ?_ ?_,
    hp hZ (hT.trans hZ') ?_ ?_ ?_ ?_⟩
  · rw [hg]
    exact Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 (hB hi)
  · rw [heq]
    exact fun _ h => tip_inside hM hr hl ((mem_sites hb.bounded).mp h)
  · rw [hg]
    intro i hi'
    obtain ⟨hj',hk'⟩ := Finset.mem_sdiff.mp hi'
    rw [heq]
    apply tip_out hs
    intro hh
    have hW : position ω i ∈ base M r := by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hj').1 with h|h
      · exact (mem_sites hw.bounded).mp h
      rcases Finset.mem_union.mp h with h|h
      · exact (htip (.inr ((mem_sites hx.bounded).mp h)) hh).elim
      exact (htip (.inl ((mem_sites hv.bounded).mp h)) hh).elim
    exact (Finset.mem_sdiff.mp hj').2 ((mem_sites he.bounded).mpr
      ⟨⟨hW,fun hn => hk' ((mem_sites (window_slit M r s).bounded).mpr hn)⟩,hh⟩)
  · exact Finset.sdiff_subset_sdiff Finset.Subset.rfl he₁
  · exact Finset.disjoint_left.mpr fun _ hi hh => (Finset.mem_sdiff.mp hh).2 (hj (hT hi))
  · rw [heq]
    exact fun _ h => .inr (trunk_inside ((mem_sites ht.bounded).mp h))
  intro i hi'
  have hv' := trunk_out hM hr hs hl (fun hh => (Finset.mem_sdiff.mp hi').2
    ((mem_sites hw.bounded).mpr hh))
  rw [heq]
  exact ⟨hv',hv'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth.Opening
end
