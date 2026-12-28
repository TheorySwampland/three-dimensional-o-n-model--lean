module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Dyadic

/-! Build the fixed-distance contests on the projection of the
given ultrafilter, then pass to infinite distance on the prescribed
pair. The local predictions and branch comparisons concern only the
original wall experiments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Sector

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function Critical Uniqueness
open scoped Classical Topology
open Selection.Threshold (Fiber)
open NonGaussian (betaChi)
open Wall.Separation
open Delete.Exterior (limits Compare)

variable {ι : Type} {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
  [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {l : Filter ι} {j : ι → ℕ} {P : Fiber}
  {C : ℝ → Frame P l} {R : Label Γ → Requirement P l (u ∘ j)}
  {H : Sector P Γ} {Y : H.Family C R} {k : Label Γ}
  {U : Ultrafilter (ℕ × ι)} {V : Ultrafilter (ℝ × ℕ × ι)}
  {h : Realizes ν S p u Q}

def Cuts (H : Sector P Γ) (Y : H.Family C R) (k : Label Γ)
    (h : Realizes ν S p u Q) (U : Ultrafilter (ℕ × ι)) : Prop :=
  ∀ t > (0:ℝ), ∃ᶠ m in atTop,
    ∃ (c : Patch.Cut (U : Filter (ℕ × ι)) (fun z => box ⌊t * u (j z.2)⌋₊))
      (L : ℕ × ι → SpinConfiguration 2 → Γ),
      c.Local h (fun z => j z.2) t L ∧ c.Measures (H.experiments Y k m) k.val L

omit [Countable Γ] [MeasurableSingletonClass Γ] in
theorem Cuts.opened (ho : H.Cuts Y k h U) (hj : Tendsto j l atTop)
    (hU : (U : Filter (ℕ × ι)) ≤ atTop.curry l) (t : ℝ) (ht : 0 < t) :
    ∃ᶠ m in atTop, Patch.Opened h U (fun z => j z.2)
      (fun z => (Y k).Q (Axial.far m,z)) t k.val := by
  have hn := h.strict.tendsto_atTop.comp hj
  refine ((ho t ht).and_eventually (H.contest Y k hn ht)).mono ?_
  rintro m ⟨⟨c,L,hc,hl⟩,hm⟩
  exact ⟨_,c,L,_,H.target Y k m,hm _ hU,hc,hl⟩

theorem magnetic (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hj : Tendsto j l atTop) (ht : Current.BoundedTwist)
    (hV : (V : Filter (ℝ × ℕ × ι)) ≤ limits l atTop)
    (ho : H.Cuts Y k h (V.map Prod.snd))
    (hu : Compare l atTop (u ∘ j)
      (Axial.shifted (u ∘ j) (Y k).K (P.bottom (H.charge k))) (P.bottom (H.charge k)))
    {B W : ℝ} (hd : Delete.Exterior.Decay l atTop (u ∘ j)
      (Axial.shifted (u ∘ j) (Y k).K (P.bottom (H.charge k))) (P.bottom (H.charge k)) B W) :
    Exclusion.Magnetic (V : Filter (ℝ × ℕ × ι)) (fun z => j z.2.2) (Y k).Q h := by
  have hn := h.strict.tendsto_atTop.comp hj
  have hs := Distance.uniform hn (Y k).near (Y k).inner (Y k).outer hu
  obtain ⟨_,hb⟩ := hd.sourceBounds ht hn (Y k).outer (Y k).near (Y k).far
  exact Distance.dyadic h hν hS hp hj ht hb ((Y k).mass hn) hs hV k.property
    (ho.opened hj (Distance.project hV))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Sector
end
