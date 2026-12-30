module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Separate.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Port.Mean

/-! Take the complement in the finite cube. Its price then has
a limit through fixed windows and a uniform bound for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim

open Filter MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Rim Equator.Ring Equator.Arm.Opening Equator.Arm.Buffer
open Equator.Ring.Belt (remote remote_le mem_remote)

section

variable {ι : Type*} [Fintype ι] {A C X : Set ℂ} {P H B : ι → Set ℂ}

theorem pure_bound (β : Length.Band) (ha : Sweep.Window A)
    (hc : Sweep.Window C) (hx : Sweep.Window X)
    (hp : ∀ i, Sweep.Window (P i)) (hh : ∀ i, Sweep.Window (H i)) (hb : ∀ i, Sweep.Window (B i))
    {c : ℝ}
    (h : ∀ ω : Circle × ℂ, ∀ᶠ n in atTop,
      Finite.fee (record β n ∅) (sites ω A) (sites ω C) (sites ω X) ≤
        3*c + ∑ i, Finite.fee (record β n ∅) (sites ω (P i)) (sites ω (H i)) (sites ω (B i))) :
    price (Surface.entropy β) A C X ≤ 3*c + ∑ i, price (Surface.entropy β) (P i) (H i) (B i) := by
  have hbox := Surface.partition β
  let F (i : ι) := reading (Surface.entropy β) (P i) (H i) (B i)
  have hω (ω : Circle × ℂ) :
      Finite.fee (Surface.entropy β) (sites ω A) (sites ω C) (sites ω X) ≤
        3*c + ∑ i, F i ω := by
    apply le_of_tendsto_of_tendsto _ _ (h ω)
    · exact Finite.tendsto hbox _ _ _
    exact tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun i _ =>
      Finite.tendsto hbox (sites ω (P i)) (sites ω (H i)) (sites ω (B i)))
  have hm (i : ι) := mean (Surface.entropy β) (hp i) (hh i) (hb i)
  have hi (i : ι) (_ : i ∈ Finset.univ) : Integrable (F i) Sweep.law := (hm i).1
  have hconst := integrable_const (μ := Sweep.law) (3*c)
  obtain ⟨hl,he⟩ := mean (Surface.entropy β) ha hc hx
  rw [← he]
  refine (integral_mono hl
    (hconst.add (integrable_finsetSum _ hi)) hω).trans_eq ?_
  rw [integral_add' hconst (integrable_finsetSum _ hi),integral_finsetSum _ hi]
  refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ => (hm i).2)

end

section

open UniqueCFT.Entropy.Partition

variable {ι : Type} [Fintype ι] {q s R c : ℝ} {A C T : Set ℂ}
    (b : Belt ι q s R A C T)

theorem finite (β : Length.Band) (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1/8000)
    (ha : Sweep.Window A) (hc : Sweep.Window C) (ω : Circle × ℂ)
    (h : ∀ X : Finset Sweep.Site, ∀ᶠ n in atTop, Surface.Region.Bound β q s R c b.o ω X n) :
    ∀ᶠ n in atTop, cmi (record β n ∅) (sites ω A) (sites ω C) (remote ω T n) ≤
      3*(c*(R/s)^2) + ∑ i, Finite.fee (record β n ∅)
        (sites ω ((b.port i).lip q)) (sites ω ((b.port i).high q)) (sites ω (b.port i).low) := by
  have hw := b.w_le ω hc
  have hy := b.record_subset ω
  have hy' := hy.trans Finset.sdiff_subset
  have hac := sites_disjoint ha hc b.hAC ω
  filter_upwards [Equator.Plane.Limit.eventually_layer (sites ω A),Equator.Plane.Limit.eventually_layer (sites ω C),
    h (sites ω A ∪ sites ω b.K),h (sites ω b.W),b.cap ω hs hu ha hc] with n hnA hnC hwide hn hcap
  have ht := remote_le ω T n
  have htc := b.off_c ω hc n
  have hown := hy'.trans hnC
  refine Equator.Ring.Cut.bound (record_law β n) hnA ht hnC (b.off_a ω ha n) hac htc
    hw (b.k_le ω hc) (K₂ := (sites ω C \ sites ω b.W) \ sites ω b.K) rfl
    (b.tip_subset ω) (b.tip_disjoint ω hs hu) (b.core_subset ω) ?_ ?_ ?_ hcap
  · exact hwide _ _ _ (Finset.Subset.refl _)
      (Finset.union_subset ht (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hnC)))
      (Finset.empty_subset _) (by simp) (by simp) (b.bound_ak ω ha hc) (b.distance ω ha hc n)
  · exact hn _ _ _ Finset.sdiff_subset Finset.sdiff_subset hown
      ((disjoint_sdiff_self_right.mono_left Finset.sdiff_subset).mono_right hy)
      (disjoint_sdiff_self_left.mono_right
        (hy'.trans Finset.subset_union_right))
      (fun _ hi => b.bound_w ω hc _ (Finset.mem_sdiff.mp hi).1) (b.away ω hc n)
  · exact hn _ _ _ (b.core_subset ω)
      (Finset.union_subset (Finset.union_subset hnA ht)
        (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hnC))) hown
      ((disjoint_sdiff_self_right.mono_left (b.core_subset ω)).mono_right hy)
      (Finset.disjoint_union_left.mpr ⟨(Finset.disjoint_union_left.mpr
        ⟨hac.mono_right hy',htc.mono_right hy'⟩),disjoint_sdiff_self_left⟩)
      (fun _ hi => b.bound_w ω hc _ (b.core_subset ω hi)) (b.outside ω hs hq hu ha hc n)

end

variable
    {ι : Type} [Fintype ι] {q s R c : ℝ} {A C Q : Set ℂ}
    (b : Belt ι q s R A C Qᶜ)

theorem belt_price (β : Length.Band) (ht : TranslationInvariant (Surface.entropy β))
    (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1/8000)
    (ha : Sweep.Window A) (hc : Sweep.Window C) (hw : Sweep.Window Q)
    (h : ∀ ω X, ∀ᶠ n in atTop, Surface.Region.Bound β q s R c b.o ω X n) :
    price (Surface.entropy β) A C (Q \ (A ∪ C)) ≤
      3*(c*(R/s)^2) + (Fintype.card ι:ℝ)*G (Surface.entropy β) (ρ*s) (ρ*s/8) (q*(ρ*s)) := by
  let X := Q \ (A ∪ C)
  have hx : Sweep.Window X := hw.sdiff (ha.union hc)
  have haQ : A ⊆ Q := fun x hx => by
    by_contra hn
    exact disjoint_left.mp b.hAT hx hn
  have hcQ : C ⊆ Q := fun x hx => by
    by_contra hn
    exact disjoint_left.mp b.hTC hn hx
  have hq' : A ∪ C ∪ X = Q := union_sdiff_cancel (union_subset haQ hcQ)
  have hax : Disjoint A X := disjoint_sdiff_self_right.mono_left subset_union_left
  have hcx : Disjoint C X := disjoint_sdiff_self_right.mono_left subset_union_right
  apply le_trans (pure_bound β ha hc hx
    (P := fun i => (b.port i).lip q) (H := fun i => (b.port i).high q)
    (B := fun i => (b.port i).low) (fun i => (b.port i).window_lip q)
    (fun i => (b.port i).window_high q) (fun i => (b.port i).window_low) (c := c*(R/s)^2) ?_)
  · simp only [Port.price _ ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,le_refl]
  intro ω
  filter_upwards [Equator.Plane.Limit.eventually_layer (sites ω A),Equator.Plane.Limit.eventually_layer (sites ω C),
    Equator.Plane.Limit.eventually_layer (sites ω X),finite b β hs hq hu ha hc ω (h ω)] with n hnA hnC hnX hn
  rw [Pure.complement (record_law β n) hnA hnC hnX (sites_disjoint ha hc b.hAC ω)
    (sites_disjoint ha hx hax ω) (sites_disjoint hc hx hcx ω),
    ← sites_union ha.bounded hc.bounded,← sites_union (ha.union hc).bounded hx.bounded,hq']
  have hfull : Equator.Plane.layer n \ sites ω Q = remote ω Qᶜ n := by
    ext i
    rw [Finset.mem_sdiff,mem_remote,mem_sites hw.bounded,mem_compl_iff]
  rwa [hfull]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim
end
