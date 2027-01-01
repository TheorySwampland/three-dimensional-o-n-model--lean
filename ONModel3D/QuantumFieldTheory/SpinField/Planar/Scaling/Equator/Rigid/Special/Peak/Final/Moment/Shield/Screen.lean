module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Representative

/-! Transfer a translated screen to the physical mean and covariance. Both orientations of a local increase use the same estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open StatisticalMechanics
open Equator.Quiet.Profile.Price (Charged mean weight)


variable {Ω D I J : Finset Site} {a v : Site → ℝ} {X Y : Observable} {M N ε : ℝ}
    {R d : ℕ} {t : Site}
variable {F : Frame} {f g : Point 2 → ℝ}

def Screen (F : Frame) (f : Point 2 → ℝ) (t : Site) (R d : ℕ) (ε : ℝ) :=
  ∀ᶠ Ω : Finset Site in atTop, Shield.Screened Ω (moved t (F.site f)) R d ε

theorem move_top (t : Site) : Tendsto (fun n => move t (box n)) atTop atTop := by
  refine tendsto_atTop.2 fun I => ?_
  filter_upwards [eventually_subset_box (move (-t) I)] with n hn
  exact (move_back t I).symm.subset.trans (move_mono t hn)

theorem Screen.pair (hs : Screen F f t R d ε) (hν : IsFreeBoundaryState betaChi F.ν)
    (hr : 0 < F.ρ) (hf : CompactSource f) (h : 0 ≤ f)
    (hi : move t I ⊆ box R) (hj : Disjoint (move t J) (box d))
    (hp : Paid I (F.site f) X M) (hq : Paid J (F.site f) Y N) :
    |cov F f X Y| ≤ ε*M*N := by
  have he : DependsOn (X*Y) (↑(I ∪ J) : Set Site) := fun _ _ e => congrArg₂ (· * ·)
    ((hp.support.mono (Finset.coe_subset.mpr Finset.subset_union_left)) e)
    ((hq.support.mono (Finset.coe_subset.mpr Finset.subset_union_right)) e)
  have ha := Frame.mean_tendsto hν hr hf h hp.bounded hp.support
  have hb := Frame.mean_tendsto hν hr hf h hq.bounded hq.support
  have hc := Frame.mean_tendsto hν hr hf h (hp.bounded.mul hq.bounded) he
  refine le_of_tendsto (hc.sub (ha.mul hb)).abs ?_
  filter_upwards [(move_top t).eventually hs,eventually_subset_box I,eventually_subset_box J]
    with n hn hI hJ
  have hm := hn.paid (paid_move t hp) (paid_move t hq) (move_mono t hI) (move_mono t hJ) hi hj
  rw [cov_move t _ _ hp.bounded hq.bounded] at hm
  exact hm

def Opposite (t : Site) (R d : ℕ) (v : Site → ℝ) (I : Finset Site) :=
  (move t I ⊆ box R ∧ ∀ i ∈ box d, moved t v i = 0) ∨
  (Disjoint (move t I) (box d) ∧ ∀ i ∉ box R, moved t v i = 0)

theorem Opposite.mono (h : Opposite t R d v I) (hs : J ⊆ I) : Opposite t R d v J := by
  rcases h with ⟨hi,hv⟩|⟨hi,hv⟩
  · exact Or.inl ⟨(move_mono _ hs).trans hi,hv⟩
  exact Or.inr ⟨hi.mono_left (move_mono _ hs),hv⟩

theorem Screen.change (hs : Screen F f t R d ε) (hν : IsFreeBoundaryState betaChi F.ν)
    (hr : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g) (h : 0 ≤ f) (he : f ≤ g)
    (hi : Opposite t R d (F.site (g-f)) I) (hp : Paid I (F.site f) X M) :
    |F.mean g X - F.mean f X| ≤ ε*M := by
  have hv : 0 ≤ moved t (F.site (g-f)) := fun i => Frame.site_nonneg hr (sub_nonneg.mpr he) (-t+i)
  have ha := Frame.mean_tendsto hν hr hf h hp.bounded hp.support
  have hb := Frame.mean_tendsto hν hr hg (h.trans he) hp.bounded hp.support
  refine le_of_tendsto (hb.sub ha).abs ?_
  filter_upwards [(move_top t).eventually hs,eventually_subset_box I,
    (move_top t).eventually (eventually_ge_atTop (box R))] with n hn hI hR
  have hh : moved t (F.site g) = moved t (F.site f) + moved t (F.site (g-f)) := by
    rw [Frame.site_sub hr hg.integrable hf.integrable]
    funext i
    simp [moved]
  change |mean (box n) (F.site g) X - mean (box n) (F.site f) X| ≤ _
  rw [← mean_move t _ _ hp.bounded.1,← mean_move t (box n) (F.site f) hp.bounded.1,hh]
  rcases hi with ⟨hi,hs⟩|⟨hi,hs⟩
  · exact hn.change _ _ ((paid_move t hp).charged_left (move_mono t hI) hi) _ hv hs
  exact reverse_change hn (hR (Construction.Displacement.origin_mem _))
    (fun i => Frame.site_nonneg hr h (-t+i)) hv hR hs (paid_move t hp) (move_mono t hI) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
