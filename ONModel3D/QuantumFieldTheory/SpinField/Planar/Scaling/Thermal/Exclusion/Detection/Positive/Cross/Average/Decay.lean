module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Wall

/-! Retain the quantitative gap on the very same refinement used
for the annular magnetic laws and the marked trials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function Critical Uniqueness
open scoped Classical Topology
open Selection.Threshold (Fiber)
open NonGaussian (betaChi)
open Signed (Sector Label)
open Mixing (spin averaged RegularHeat Order)
open Delete.Exterior (limits Motion System PointField rotated)

variable {ι : Type} {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
  [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ι} {j : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {C : ℝ → Frame P (U : Filter ι)} {R : Label Γ → Requirement P (U : Filter ι) (u ∘ j)}
  {H : Sector P Γ} {Y : H.Family C R} {k : Label Γ}
  {V : Ultrafilter (ℝ × ℕ × ι)} {A : Frame P (U : Filter ι)} {G : Motion P} {J : ℕ} {B : ℝ}

variable (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
  (hS : IsRawField S) (hp : p ≠ 0) (hj : Tendsto j ↑U atTop) (ht : Current.BoundedTwist)
  (hV : (V : Filter (ℝ × ℕ × ι)) ≤ limits (U : Filter ι) atTop)
  (ho : H.Planes Y k h (V.map Prod.snd)) (hs : System A G (u ∘ j) J B)
  (hh : RegularHeat P) (hc : G.Charge (H.charge k) (H.adjoint k))
  (hd : Order P (H.charge k)) (hf : G.Forward (P.bottom (H.charge k)) (P.ground (H.charge k)))
  (hk : PointField A (G.orbit (P.bottom (H.charge k)) (P.ground (H.charge k)))
    (P.bottom (H.charge k)) (Y k).K)
  (hr : ∀ t > (0:ℝ), Tendsto (fun i => dist
    (spin (A.lift i (G.orbit (P.bottom (H.charge k)) (P.ground (H.charge k)) t)))
    (A.lift i (G.orbit (P.bottom (H.charge k)) (P.ground (H.charge k)) t))) ↑U (𝓝 0))

include h hν hS hp hj ht hV ho hs hh hc hd hf hk hr

theorem witness_decay :
    Exclusion.Magnetic (V : Filter _) (fun z => j z.2.2) (fun z => averaged ((Y k).Q z)) h ∧
    (∃ D, Marks (V : Filter _) (fun z => u (j z.2.2))
      (fun z => averaged ((Y k).Q z)) (P.bottom (H.charge k)) D) ∧
    ∃ α D, P.bottom (H.charge k) < α ∧
      Detection.Decay (V : Filter _) (fun z => u (j z.2.2))
        (fun z => averaged ((Y k).Q z)) α (P.bottom (H.charge k)) D := by
  obtain ⟨hm,hb⟩ := witness h hν hS hp hj ht hV ho hs hh hc hd hf hk hr
  have hn := h.strict.tendsto_atTop.comp hj
  obtain ⟨_,_,he⟩ := (hs.axis hn hf).decay hk ht hn
  obtain ⟨_,ha⟩ := rotated (Y k).near (Y k).far (Y k).outer he ht hn
  obtain ⟨α,D,hα,_,_,hw⟩ := hs.inspect ht hn hh hc (H.positive k).le hd (H.simple k)
    hf hk (Y k).inner hr ha
  exact ⟨hm,hb,α,D,hα,fun r s hs' hr' n hn' => (hw r s hs' hr' n hn').filter_mono hV⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
