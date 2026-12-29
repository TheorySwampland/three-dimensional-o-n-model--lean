module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Port.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Pure

/-! Close the outer test by purity before taking the infinite-volume
limit. This procedure keeps the entire exterior as a single test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Belt

open Filter MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Rim Arm.Buffer

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {ι : Type} [Fintype ι] {q s R c : ℝ} {A C Q : Set ℂ}
    (b : Belt ι q s R A C Qᶜ)

theorem mean (hν : IsFreeBoundaryState betaChi ν) (ht : TranslationInvariant (Plane.entropy ν))
    (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1/8000)
    (ha : Sweep.Window A) (hc : Sweep.Window C) (hw : Sweep.Window Q)
    (h : ∀ ω X, ∀ᶠ n in atTop, Region.Bound q s R c b.o ω X n) :
    price (Plane.entropy ν) A C (Q \ (A ∪ C)) ≤
      3*(c*(R/s)^2) + (Fintype.card ι:ℝ)*G (Plane.entropy ν) (ρ*s) (ρ*s/8) (q*(ρ*s)) := by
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
  apply le_trans (Pure.bound hν ha hc hx
    (P := fun i => (b.port i).lip q) (H := fun i => (b.port i).high q)
    (B := fun i => (b.port i).low) (fun i => (b.port i).window_lip q)
    (fun i => (b.port i).window_high q) (fun i => (b.port i).window_low) (c := c*(R/s)^2) ?_)
  · simp only [Port.price _ ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,le_refl]
  intro ω
  filter_upwards [Plane.Limit.eventually_layer (sites ω A),Plane.Limit.eventually_layer (sites ω C),
    Plane.Limit.eventually_layer (sites ω X),b.finite hs hq hu ha hc ω (h ω)] with n hnA hnC hnX hn
  rw [Pure.complement (Plane.record_law n) hnA hnC hnX (sites_disjoint ha hc b.hAC ω)
    (sites_disjoint ha hx hax ω) (sites_disjoint hc hx hcx ω),
    ← sites_union ha.bounded hc.bounded,← sites_union (ha.union hc).bounded hx.bounded,hq']
  have hfull : Plane.layer n \ sites ω Q = remote ω Qᶜ n := by
    ext i
    rw [Finset.mem_sdiff,mem_remote,mem_sites hw.bounded,mem_compl_iff]
  rwa [hfull]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Belt
end
