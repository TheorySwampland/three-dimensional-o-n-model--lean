module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Series

/-! Transfer the approximations only in the central range used by removal and evaluate the physical report limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology
open Real (exp)
open Metric
open Finset hiding expect

variable {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A}
    {s t : ℝ} {P : ℕ → Test A → ℂ → ℂ}

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    {v : A → ℂ → ℂ} {δ K : ℝ} {p : ℕ × ℕ → Letters A}

theorem Consistent.precision (h : Consistent P T t) (hp : Guide P s)
    (hd : ∀ m, (T m).Disk δ K) (hw : Weights T v) :
    Translation.Precision (fun m => (T m).removal) (central P) (fun j u => jet (v u) j) where
  size p k ε hε := by
    filter_upwards [h.small hp p k hε,weight_size hd k hε] with m hm hn n he
    refine ⟨fun r hr f hf => ?_,fun x _ j _ hj u => hn x j hj u⟩
    rw [(T m).read_eq ∅ hf.choose_spec.2.2 r]
    exact hm n he r hr hf
  close p k := by
    obtain ⟨c,hc,he⟩ := h.rate hp p k
    obtain ⟨d,hd',hb⟩ := hw.all k
    refine ⟨min c d,lt_min hc hd',?_⟩
    filter_upwards [he,hb] with m hm hn n hnm
    refine ⟨fun r hr f hf => ?_,fun x hx j hj hj' u =>
      (hn n hnm x hx j hj hj' u).trans (exp_compare (min_le_right ..) m)⟩
    rw [(T m).read_eq ∅ hf.choose_spec.2.2 r]
    exact (hm n hnm r hr hf).trans (exp_compare (min_le_left ..) m)

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem Consistent.reports (h : Consistent P T t) (hp : Guide P s)
    (ht : |t| < s/2) (he : Reports T p t) :
    LocalSeries (atTop.curry atTop) p (central P) t := by
  intro V f hf
  obtain ⟨z,hz,hs⟩ := h.measured hp ht hf
  refine ⟨z,?_,hs⟩
  intro W hW
  obtain ⟨O,hO,ho,hz'⟩ := _root_.mem_nhds_iff.mp hW
  refine mem_curry_iff.mpr ?_
  filter_upwards [he hf,hz.eventually (ho.mem_nhds hz')] with m hm hn
  exact (hm.eventually (ho.mem_nhds hn)).mono fun _ hi => hO hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior
end
