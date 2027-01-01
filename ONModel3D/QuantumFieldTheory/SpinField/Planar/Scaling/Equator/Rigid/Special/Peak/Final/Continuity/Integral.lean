module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Support

/-! A compact parameter set and common support give a
single integrable majorant. Apply this once in space and
once in the path parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical NonGaussian Stress.Fixed Source.Motion Source.Lattice

variable {A : Type*} [TopologicalSpace A] [FirstCountableTopology A] [CompactSpace A]

theorem integrate {B : Type*} [TopologicalSpace B] [T2Space B]
    [MeasurableSpace B] [OpensMeasurableSpace B] {μ : Measure B} [IsLocallyFiniteMeasure μ]
    {K : Set B} {f : A → B → ℝ} (hK : IsCompact K)
    (hc : Continuous (fun p : A × K => f p.1 p.2)) :
    Continuous (fun a => ∫ x in K, f a x ∂μ) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine continuous_of_dominated (F := f) (bound := fun _ => C) ?_ ?_
    (integrableOn_const hK.measure_lt_top.ne) ?_
  · intro a
    have ha : ContinuousOn (f a) K :=
      continuousOn_iff_continuous_domRestrict.mpr (hc.comp (continuous_const.prodMk continuous_id))
    exact ha.aestronglyMeasurable hK.measurableSet
  · exact fun a => (ae_restrict_mem hK.measurableSet).mono fun x hx =>
      hC (a,⟨x,hx⟩) (mem_univ _)
  exact (ae_restrict_mem hK.measurableSet).mono fun x hx =>
    hc.comp (continuous_id.prodMk (continuous_const (y := (⟨x,hx⟩ : K))))

theorem spatial {t s u : A → ℝ} {F : Frame} {w : Window} {n h m : ℝ}
    (ht : Continuous t) (hs : Continuous s) (hu : Continuous u)
    (hm : 0 < m) (hp : ∀ a, m ≤ s a) (hr : ∀ a, 0 ≤ u a)
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : 0 < w.f) (hn : 0 ≤ n) (hh : 0 < h) (hd : h ≤ exp (-n)) (ε : ℝ) :
    Continuous (fun a => ∫ x, outer (t a) (s a) n x (u a) *
      moment F w (t a) (s a) ε h x (u a)) := by
  obtain ⟨H⟩ := window_bound n
  let K := Metric.closedBall (0 : Point 2) (H.R / √m)
  have hK : IsCompact K := isCompact_closedBall _ _
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f := fun a x => outer (t a) (s a) n x (u a) * moment F w (t a) (s a) ε h x (u a)
  have hc : Continuous (fun p : A × K => f p.1 p.2) :=
    integrand (ht.comp continuous_fst) (hs.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd) (hu.comp continuous_fst)
      (fun p => hm.trans_le (hp p.1)) (fun p => hr p.1) hν hρ hA hf hn hh hd ε
  refine (integrate (μ := volume) (f := f) hK hc).congr fun a =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  by_contra he
  have hz : Source.Cap.window n (atPoint (s a) x) ≠ 0 :=
    fun h => he (by simp only [f,outer,h,zero_mul])
  have hb := (Source.Diagonal.active_radius H hz).2
  rw [atPoint,norm_smul,norm_neg,Real.norm_of_nonneg (sqrt_nonneg _)] at hb
  apply hx
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ (sqrt_pos.mpr hm),mul_comm]
  exact (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (hp a)) (norm_nonneg _)).trans hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity
end
