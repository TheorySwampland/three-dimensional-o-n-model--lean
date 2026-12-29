module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Limit
import Mathlib.Tactic.Linarith

/-! # Replacing the seam by its measured ends

The same pair of end records is used on the tip test and the
run test. Each complement appearing on the other side may occupy
the entire available volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening

open MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)

open Slot (charge)


variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {r κ c d : ℝ} {V : Set ℂ}

theorem paired {p q : Panel} {A B : Finset Sweep.Site}
    (h : Box S Λ R) (ht : ∀ᶠ n in atTop, Ready (Λ n) (R n) ω p q r κ c)
    (hd : Disjoint A B)
    (ha : ∀ i ∈ A, p.inside (position ω i)) (hb : ∀ i ∈ B, p.out (κ*r/4) (position ω i))
    (hp : p = q) :
    cmi S A ∅ B ≤ budget c κ := by
  subst q
  refine le_of_tendsto (h.tendsto_info A B) ?_
  filter_upwards [ht,h.grow.eventually_ge_atTop A,h.grow.eventually_ge_atTop B] with n hn ha' hb'
  exact hn (Finset.empty_subset _) (by simpa using ha') (by simpa using hb') hd
    (fun i hi => .inr (ha _ hi)) (fun i hi => ⟨hb _ hi,hb _ hi⟩)

theorem sample_bound (h : Box S Λ R) (hc : 0 ≤ c) (hk : 0 < κ) (hu : κ ≤ 1/1024)
    (hr : 0 < r) (hd : d ≤ κ*r/4) (ha : Window.Pulse.Tube.Box.Bound Λ R ω c d)
    (hv : Sweep.Window V) (hf : V ⊆ {z : ℂ | r < z.re ∨ z.im < -2*r}) :
    cmi S (sites ω (square r)) (sites ω (base r)) (sites ω V) ≤
      budget c κ + loss S (sites ω (base r)) (sites ω (record r (κ*r)))
        (sites ω (square r ∪ V)) + (budget c κ + budget c κ) := by
  let s := κ*r
  have hs : 0 < s := mul_pos hk hr
  have hl : s ≤ r/1024 := by linarith only [mul_le_mul_of_nonneg_right hu hr.le]
  have hw := window_base r
  have hx := window_square r
  have hi := window_inner r s
  have ho := window_outer r s
  have he := window_record r s
  have hb := window_tip r s
  have ht := window_trunk r s
  have htip : V ∪ square r ⊆ (left r s ∪ upper r s)ᶜ := by
    intro z hz hm
    rcases hz with h|h
    · rcases hf h with ha|ha <;> rcases hm with ⟨hh,hg⟩|⟨hh,hg⟩ <;>
        linarith only [ha,abs_lt.mp hh,hg,hl,hr]
    rcases hm with ⟨hh,hg⟩|⟨hh,hg⟩ <;>
      linarith only [h.2.1,h.2.2.1,abs_lt.mp hh,hl,hr]
  have h₁ : Disjoint (inner r s) (outer r s) := by
    refine Set.disjoint_left.mpr fun z ha hb => ?_
    rcases hb.2 with hh|hh <;> linarith only [ha.2.1,ha.2.2,hh,hs]
  have h₂ : Disjoint (square r) (base r) :=
    Set.disjoint_left.mpr fun _ ha hb => ha.2.1.not_ge hb.1
  have h₃ : Disjoint V (base r) := by
    refine Set.disjoint_left.mpr fun z hz hw' => ?_
    exact (hf hz).elim (fun hh => hw'.2.1.not_ge hh.le) fun hh => hw'.2.2.1.not_ge hh.le
  have h₄ : Disjoint (square r ∪ inner r s) (V ∪ outer r s) := by
    have h₀ : Disjoint (square r) V := Set.disjoint_left.mpr fun _ hz hv =>
      (hf hv).elim (fun hh => by linarith only [hr,hz.2.1,hh])
        (fun hh => by linarith only [hr,hz.2.2.1,hh])
    exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr
      ⟨h₀,h₂.mono_right Set.inter_subset_left⟩,
      Set.disjoint_union_right.mpr ⟨h₃.symm.mono_left Set.inter_subset_left,h₁⟩⟩
  have h₅ : tip r s ∪ trunk r s = slit r s :=
    by ext; simp only [trunk,tip,Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]; tauto
  have hd' := sites_disjoint (hx.union hi) (hv.union ho) h₄ ω
  rw [sites_union hx.bounded hi.bounded,sites_union hv.bounded ho.bounded] at hd'
  have hg : sites ω (tip r s) ∪ sites ω (trunk r s) = sites ω (slit r s) := by
    rw [← sites_union hb.bounded ht.bounded,h₅]
  have hj : sites ω (slit r s) ⊆ sites ω (base r) :=
    sites_mono hw.bounded Set.sdiff_subset ω
  rw [sites_union hx.bounded hv.bounded]
  refine sample h (K := sites ω (inner r s)) (J := sites ω (outer r s))
    (sites_mono hw.bounded Set.inter_subset_left ω)
    (sites_mono hw.bounded Set.inter_subset_left ω) (sites_disjoint hi ho h₁ ω)
    (sites_disjoint hx hw h₂ ω) (sites_disjoint hv hw h₃ ω) hd'
    (sites_mono hw.bounded (record_subset r s) ω)
    (sites_disjoint hb ht (Set.disjoint_left.mpr fun _ ha hb => hb.2 ha) ω) (hg.le.trans hj)
    (by
      rw [hg]
      exact sites_disjoint he (window_slit r s)
        (Set.disjoint_left.mpr fun _ ha hb => ha.1.2 hb) ω) ?_ ?_ ?_
  · have hye : base r \ slit r s = inner r s ∪ outer r s := by
      unfold slit inner outer
      grind
    rw [hg,← sites_sdiff hw.bounded (window_slit r s).bounded,hye,
      sites_union hi.bounded ho.bounded]
  · obtain ⟨hw',_,_,_⟩ := fit hr hs hl
    refine paired h (ready hc hk hr hd h ha hw' hw') hd' ?_ ?_ rfl
    · rw [← sites_union hx.bounded hi.bounded]
      exact fun _ h => retained hr hl ((mem_sites (hx.union hi).bounded).mp h)
    rw [← sites_union hv.bounded ho.bounded]
    exact fun _ h => apart hr hs hl hf ((mem_sites (hv.union ho).bounded).mp h)
  obtain ⟨_,h₁',h₂',h₃'⟩ := fit hr hs hl
  filter_upwards [ready hc hk hr hd h ha h₁' h₂',ready hc hk hr hd h ha h₃' h₃',
    h.grow.eventually_ge_atTop (sites ω (base r) ∪ (sites ω (square r) ∪ sites ω V))]
    with n hn hp hL
  have hu' : sites ω (base r) ⊆ Λ n := Finset.subset_union_left.trans hL
  have he₁ := sites_mono hw.bounded (record_subset r s) ω
  have he₂ := sites_disjoint he (window_slit r s)
    (Set.disjoint_left.mpr fun _ ha hb => ha.1.2 hb) ω
  have hB : sites ω (tip r s) ⊆ sites ω (slit r s) :=
    sites_mono (window_slit r s).bounded Set.inter_subset_left ω
  have hT : sites ω (trunk r s) ⊆ sites ω (slit r s) :=
    sites_mono (window_slit r s).bounded Set.sdiff_subset ω
  have hZ : sites ω (record r s) ⊆ Λ n := he₁.trans hu'
  have hZ' : sites ω (slit r s) ⊆ Λ n \ sites ω (record r s) :=
    Finset.subset_sdiff.mpr ⟨hj.trans hu',he₂.symm⟩
  refine ⟨hn hZ (hB.trans hZ') (Finset.sdiff_subset.trans
    (Finset.sdiff_subset_sdiff (show sites ω (base r) ∪ (sites ω (square r) ∪ sites ω V) ⊆ Λ n
      from hL) (Finset.Subset.rfl))) ?_ ?_ ?_,
    hp hZ (hT.trans hZ') ?_ ?_ ?_ ?_⟩
  · rw [hg]
    exact Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 (hB hi)
  · exact fun _ h => tip_inside hr hl ((mem_sites hb.bounded).mp h)
  · rw [hg]
    intro i hi'
    obtain ⟨hj',hk'⟩ := Finset.mem_sdiff.mp hi'
    apply tip_out hs
    intro hh
    have hW : position ω i ∈ base r := by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hj').1 with h|h
      · exact (mem_sites hw.bounded).mp h
      rcases Finset.mem_union.mp h with h|h
      · exact (htip (.inr ((mem_sites hx.bounded).mp h)) hh).elim
      exact (htip (.inl ((mem_sites hv.bounded).mp h)) hh).elim
    exact (Finset.mem_sdiff.mp hj').2 ((mem_sites he.bounded).mpr
      ⟨⟨hW,fun hn => hk' ((mem_sites (window_slit r s).bounded).mpr hn)⟩,hh⟩)
  · exact Finset.sdiff_subset_sdiff Finset.Subset.rfl he₁
  · exact Finset.disjoint_left.mpr fun _ hi hh => (Finset.mem_sdiff.mp hh).2 (hj (hT hi))
  · exact fun _ h => .inr (trunk_inside ((mem_sites ht.bounded).mp h))
  intro i hi'
  have hv' := trunk_out hr hs hl (fun hh => (Finset.mem_sdiff.mp hi').2
    ((mem_sites hw.bounded).mpr hh))
  exact ⟨hv',hv'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening
end
