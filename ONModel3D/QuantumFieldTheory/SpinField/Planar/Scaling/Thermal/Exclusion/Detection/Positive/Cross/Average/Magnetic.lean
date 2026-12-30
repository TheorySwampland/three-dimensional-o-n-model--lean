module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Closing

/-! Magnetic singularity for the quarter-averaged source follows
from the wall experiments for the original disks. The comparison
requires no new branch measures for the rotated copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function Critical Uniqueness
open scoped Classical Topology
open Selection.Threshold (Fiber)
open NonGaussian (betaChi)
open Wall.Separation
open Signed (Sector Label)
open Mixing (averaged)
open Delete.Exterior (limits Compare rotated represented represented_near)
open Axial (far shifted)

variable {ι : Type} {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
  [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {l : Filter ι} {j : ι → ℕ} {P : Fiber}
  {C : ℝ → Frame P l} {R : Label Γ → Requirement P l (u ∘ j)}
  {H : Sector P Γ} {Y : H.Family C R} {k : Label Γ}
  {U : Ultrafilter (ℕ × ι)} {V : Ultrafilter (ℝ × ℕ × ι)}
  {h : Realizes ν S p u Q}

theorem cofinal_of_cuts (hS : IsRawField S)
    (hj : Tendsto j l atTop) (hU : (U : Filter (ℕ × ι)) ≤ atTop.curry l)
    (ho : H.Cuts Y k h U) (hi : Invariant C (H.charge k)) (t : ℝ) (ht : 0 < t) :
    ∃ᶠ y : ℝ in atTop, Clear h (U : Filter (ℕ × ι)) (fun z => j z.2)
      (fun z => averaged ((Y k).Q (y,z))) t := by
  have hn := h.strict.tendsto_atTop.comp hj
  have hg := (Y k).retained.grounded hn (Y k).point
  have he := ho.opened hj hU t ht
  intro hbad
  apply he
  filter_upwards [Axial.far_limit.eventually hbad,hi,readout (Y k).inner (Y k).outer,
    Axial.far_limit.eventually_gt_atTop (2*(2*t+1))] with m hm hs hr hy hc
  exact hm (clear h hS hj ht hy hU hg hs hr (hc.clear hS k.property))

theorem cofinal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) (hU : (U : Filter (ℕ × ι)) ≤ atTop.curry l)
    (ho : H.Planes Y k h U) (hi : Invariant C (H.charge k)) (t : ℝ) (ht : 0 < t) :
    ∃ᶠ y : ℝ in atTop, Clear h (U : Filter (ℕ × ι)) (fun z => j z.2)
      (fun z => averaged ((Y k).Q (y,z))) t :=
  cofinal_of_cuts hS hj hU (ho.cuts hν hS hj hU) hi t ht

theorem magnetic_of_cuts (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hj : Tendsto j l atTop) (ht : Current.BoundedTwist)
    (hV : (V : Filter (ℝ × ℕ × ι)) ≤ limits l atTop)
    (ho : H.Cuts Y k h (V.map Prod.snd)) (hi : Invariant C (H.charge k))
    (hu : Compare l atTop (u ∘ j)
      (shifted (u ∘ j) (Y k).K (P.bottom (H.charge k))) (P.bottom (H.charge k)))
    {B W : ℝ} (hd : Delete.Exterior.Decay l atTop (u ∘ j)
      (shifted (u ∘ j) (Y k).K (P.bottom (H.charge k))) (P.bottom (H.charge k)) B W) :
    Exclusion.Magnetic (V : Filter _) (fun z => j z.2.2) (fun z => averaged ((Y k).Q z)) h := by
  have hn := h.strict.tendsto_atTop.comp hj
  have hs := Distance.uniform hn ((Y k).near.averaged (Delete.Exterior.lift hn))
    (represented_near (Y k).inner) (represented (Y k).outer) (hu.projected hn)
  obtain ⟨_,hb⟩ := rotated (Y k).near (Y k).far (Y k).outer hd ht hn
  exact Distance.slice h hν hS hp hj ht hb (hs.dyadic (mass (Y k) hn hi)) hs hV
    (cofinal_of_cuts hS hj (Distance.project hV) ho hi)

theorem magnetic (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hj : Tendsto j l atTop) (ht : Current.BoundedTwist)
    (hV : (V : Filter (ℝ × ℕ × ι)) ≤ limits l atTop)
    (ho : H.Planes Y k h (V.map Prod.snd)) (hi : Invariant C (H.charge k))
    (hu : Compare l atTop (u ∘ j)
      (shifted (u ∘ j) (Y k).K (P.bottom (H.charge k))) (P.bottom (H.charge k)))
    {B W : ℝ} (hd : Delete.Exterior.Decay l atTop (u ∘ j)
      (shifted (u ∘ j) (Y k).K (P.bottom (H.charge k))) (P.bottom (H.charge k)) B W) :
    Exclusion.Magnetic (V : Filter _) (fun z => j z.2.2) (fun z => averaged ((Y k).Q z)) h :=
  magnetic_of_cuts h hν hS hp hj ht hV (ho.cuts hν hS hj (Distance.project hV)) hi hu hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
