module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Noisy

/-! Pay the loss of information on an interior collar, then screen
its smaller boundary by a panel supported in a fixed compact subset.
All tests beyond an outer parallel surface use the same panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open Filter MeasureTheory StatisticalMechanics Critical NonGaussian Metric QFTInfra.Foundation
open Equator.Window.Ramp.Channel (State)
open Stress.Fixed.Construction.Displacement.Report.Layer (cmi)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Block
open scoped Topology

variable {ν : State} {K : Set (Point 2)} {hK : IsCompact K}
    {a : ℕ → Spacing} {v : ℚ} {s t ε : ℝ}

private theorem payment (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hs : Stable hK ν a atTop s) (hv : s < v) (hε : 0 < ε) :
    ∃ u < s, ∃ L > (0:ℝ), ∀ᶠ i in atTop, Fit.Budget ν (Recovery.Panel.mass ν (a i)) L ε
      (band hK u (a i)) (band hK s (a i)) (frame hK v (a i)) := by
  obtain ⟨t,ht,hi⟩ := hs v hv (ε/2) (half_pos hε)
  obtain ⟨p,hp,hp'⟩ := exists_between ht
  obtain ⟨q,hq,hq'⟩ := exists_between hp'
  obtain ⟨u,hu,hu'⟩ := exists_between hq'
  obtain ⟨M,r,hr,hg⟩ := scale hK ha hu
  obtain ⟨L,hL,hs'⟩ := Screen.free hν (Cover.count M 1) (ε/2) (half_pos hε)
  refine ⟨u,hu',L * Fit.factor M,mul_pos hL (Fit.factor_pos _),?_⟩
  filter_upwards [hi,hg,hr.eventually hs',adjacent hK ha hq] with i hl hx he hf
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
  have ha' : frame hK p (a i) ⊆ band hK q (a i) := Finset.sdiff_subset.trans hf
  obtain ⟨T,hT,hc,hd,hb⟩ := Cover.select (ha'.trans h₃) (by omega : r i ≤ 1*r i)
    (fun x hx => h₄ x (ha' hx))
  have hh : Screen.region T (2*r i) ⊆ band hK u (a i) := Finset.biUnion_subset.mpr hd
  have hm : Screen.Separates T (r i) (band hK t (a i)) (frame hK v (a i))
      (band hK p (a i)) :=
    ⟨hc,(frame_disjoint hK _ (hu'.trans hv).le).symm.mono_left hh,
      .inl ⟨band_mono hK _ hp.le,(frame_disjoint hK _ (hp'.trans hv).le).symm⟩⟩
  obtain ⟨Y,hy,hy'⟩ := he T hT hb
  have hz := Screen.account hν hm hy (hy' _ _ _ hm)
  refine Fit.rescale hν ⟨Y,⟨hy.1.trans hh,hy.2⟩,?_⟩ h₁ h₂
  exact hl.trans ((add_le_add_left hz _).trans_eq (by rw [add_assoc,add_halves]))

theorem Stable.noisy (hs : Stable hK ν a atTop s) (hν : IsFreeBoundaryState betaChi ν)
    (ha : Vanishing a) (hv : s < v) :
    Compression.Noisy ν (thickening s K) a
      (fun i => Recovery.location (a i) ⁻¹' thickening s K)
      (Distance.Tests (fun i => (Recovery.location (a i) ⁻¹' thickening v K)ᶜ)) := by
  intro d hd
  obtain ⟨u,hu,L,hL,hp⟩ := payment hν ha hs hv (show 0 < d^4/8 by positivity)
  refine ⟨closure (thickening u K),
    L,hK.cthickening.of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening u K),?_,hL,?_⟩
  · by_cases ht : 0 < s
    · exact (closure_thickening_subset_cthickening u K).trans
        (cthickening_subset_thickening' ht hu K)
    simp [thickening_of_nonpos (hu.le.trans (not_lt.mp ht))]
  filter_upwards [hp] with i hi
  obtain ⟨Y,hy,hc⟩ := hi
  refine ⟨Y,fun x hx => subset_closure ((mem_band hK).mp (hy.1 hx)),hy.2,?_⟩
  intro F hF
  have hb : Test F 1 := ⟨hF.1,fun σ => (abs_of_nonneg (hF.2.1 σ).1).trans_le (hF.2.1 σ).2⟩
  rw [← coe_band hK]
  have he : DependsOn F (band hK v (a i) : Set Site)ᶜ := by
    rw [coe_band]
    exact hF.2.2
  exact Exterior.far hν (hy.1.trans (band_mono hK _ hu.le)) (band_mono hK _ hv.le)
    rfl hd hc hb he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
end
