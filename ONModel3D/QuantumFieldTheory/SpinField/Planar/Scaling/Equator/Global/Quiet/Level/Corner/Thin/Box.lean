module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Slide

/-! The cost of testing the inclusion from a lower box to the commutant
of the upper box. The transfer uses strictly interior readings, so it
does not require continuity at the common edge of the boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open Set Real Filter MeasureTheory Metric
open StatisticalMechanics
open NonGaussian (betaChi)
open Loop.Time Loop.Time.Lower
open Arm.Slot.Step.Jump
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Isolated
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {W D W' D' w h K : ℝ}
    {X Y B C : Set ℂ}

private theorem box_inner [TopologicalSpace.SeparableSpace H] {E A : Set ℂ}
    {P : VonNeumannAlgebra H} (v : Vacuum Ω) (hm : PlanarLocal (planeNet N))
    (hc : CircleCover (planeNet N) 1) (hfi : ExteriorFinite Ω (planeNet N))
    (he : IsOpen E) (hb : Bornology.IsBounded E)
    (ha : IsOpen A) (hne : A.Nonempty) (hi : E ⊆ A) (hj : P ≤ (planeNet N A).commutant)
    (hx : ∀ X Y : Set ℂ, IsOpen X → IsOpen Y → closure X ⊆ Y → closure Y ⊆ E →
      mutualInfo Ω (planeNet N X) (planeNet N A).commutant - mutualInfo Ω (planeNet N Y) P ≤ K) :
    chargeAt Ω P (planeNet N A).commutant (planeNet N E) ≤ ENNReal.ofReal K := by
  obtain ⟨p,hp⟩ := exists_probe_exhaustion he
  obtain ⟨S,hs,hS⟩ := hp.matrices hm hc he hb
  have hd : Apart (planeNet N A).commutant (planeNet N E) := anti (hm.isotone hi)
  apply le_of_tendsto' (Transfers.tendsto (v.recovery.single hS) hS hj hd)
  intro n
  have hy := hb.subset (hp.subset n)
  have hf := hfi _ _ (hp.open_set n) hy ha hne ((hp.inside n).trans hi)
  have hd' := hd.mono le_rfl (hm.isotone (hp.subset n))
  apply (change_le (hS.factor n) (hs n) Ω _ _).trans
  rw [hf.charge_inclusion v.unit v.recovery (hm.matrix _ (hp.open_set n) hy) hj hd']
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨q,hq⟩ := exists_probe_exhaustion (hp.open_set n)
  have ht := hf.tendsto_inner_left v.unit hd'.symm
    (hq.inner hm.isotone hc (hp.open_set n) hy Ω)
  exact le_of_tendsto' (ht.sub_const _) fun m =>
    hx _ _ (hq.open_set m) (hp.open_set n) (hq.inside m) (hp.inside n)

/-- Any uniform lattice price for a flat aperture bounds the corresponding
local inclusion in the physical net, with both boxes slightly enlarged. -/
theorem box_charge [TopologicalSpace.SeparableSpace H] (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hr : PlanarRigid Ω (planeNet N))
    (hc : CircleCover (planeNet N) 1) (ho : Notch.Outer (planeNet N))
    (hp : Pairs Ω (planeNet N) t V) (he : Enlargement Ω (planeNet N) t V)
    (hw : w ≤ W) (hh : h ≤ D) (hW : 0 < W) (hD : 0 < D)
    (hW' : W < W') (hD' : D < D')
    (hk : ∀ᶠ r : ℝ in atTop,
      Flat.one (Plane.entropy ν) (r*W) (r*D) (r*w) (r*h) ≤ K) :
    chargeAt Ω (planeNet N (Flat.bottom W' D')) (planeNet N (rectangle (-W') W' D')).commutant
      (planeNet N (rectangle (-w) w h)) ≤ ENNReal.ofReal K := by
  have hf := hp.exterior hV ht hΩ hm ho
  have h₁ := Room.open_nonempty (hW.trans hW') (hD.trans hD')
  have hb := bounded_rectangle (-w) w h
  refine box_inner (vacuum hΩ) hm hc hf (open_rectangle _ _ _) hb (open_rectangle _ _ _) h₁
    (Room.nested (hw.trans hW'.le) (hh.trans hD'.le))
    (hm.locality (disjoint_left.mpr fun _ hz hy => hz.2.not_ge hy.2.1.le)) ?_
  intro X Y hx hy hxy hye
  have hys := subset_closure.trans hye
  have hy' := hb.subset hys
  have hx' := hy'.subset (subset_closure.trans hxy)
  obtain ⟨s,hs,hs',hsi,ht'⟩ := down_room hy hx' hxy hD'
  let P := rectangle (-W) W D
  let P' := rectangle (-W') W' D'
  let Z := down s X
  have hz := down_open s hx
  have hz' := hy'.subset (subset_closure.trans hsi)
  have hsub : Y ⊆ P := hys.trans (Room.nested hw hh)
  have h₀ : IsOpen P := open_rectangle _ _ _
  have hout := ho (bounded_rectangle (-W) W D) (down_open s (open_rectangle _ _ _))
    (down_nonempty s h₁) (Room.slide hW hD hW' hs hs')
  have hle : (planeNet N (down s P')).commutant ≤ planeNet N (closure P)ᶜ :=
    (anti hout).trans_eq (VonNeumannAlgebra.commutant_commutant _)
  have hse : Disjoint (closure Z) (closure (closure P)ᶜ) :=
    disjoint_compl_right.mono (hsi.trans hsub)
      (closure_minimal (compl_subset_compl.mpr subset_closure) h₀.isClosed_compl)
  have hi := hp.unbounded hV ht hΩ hm hz ⟨hz.measurableSet,hz'⟩ isClosed_closure.isOpen_compl hse
  have hi' : Z ⊆ Flat.bar w h := by
    intro z hZ
    have hz'' := hys (hsi (subset_closure hZ))
    exact ⟨abs_lt.mpr hz''.1,hz''.2.1.le,hz''.2.2⟩
  have hs₀ : Disjoint (closure Y) (closure (Flat.bottom W' D')) := by
    have hm₀ : closure (Flat.bottom W' D') ⊆ {z : ℂ | z.im ≤ 0} :=
      closure_minimal (fun z hz => (show z.im < 0 from hz.2).le) (isClosed_le Complex.continuous_im continuous_const)
    exact disjoint_left.mpr fun _ hy hb => (hye hy).2.1.not_ge (hm₀ hb)
  have hb₀ := (Flat.window_bottom W' D').bounded
  rw [← down_info hΩ hr hx hx' (open_rectangle _ _ _) (bounded_rectangle _ _ _) s,
    ← down_pair hΩ hr hy hy' (bottom_open W' D') hb₀ (-s)]
  exact (sub_le_sub (hi.mutual_mono hΩ hle) le_rfl).trans
    (box_far hν ht hV hΩ hm hp he hw hh hW hD hk hz ⟨hz.measurableSet,hz'⟩
      (down_open _ hy) (down_window _ hy hy') (down_open _ (bottom_open _ _))
      (down_window _ (bottom_open _ _) hb₀) hi' ht' (hsi.trans hsub) (bottom_down hW' hs hs')
      (down_gap _ hs₀))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
