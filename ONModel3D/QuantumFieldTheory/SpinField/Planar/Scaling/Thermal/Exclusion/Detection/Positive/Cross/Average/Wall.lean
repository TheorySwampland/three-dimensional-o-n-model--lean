module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Observed

/-! A physical orbit on the common Gibbs plane gives both the
exterior bound and the gap for inspections. The annular laws are
selected on one refinement of the ordered lattice limits. -/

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

theorem witness :
    Exclusion.Magnetic (V : Filter _) (fun z => j z.2.2) (fun z => averaged ((Y k).Q z)) h ∧
    ∃ D, Marks (V : Filter _) (fun z => u (j z.2.2))
      (fun z => averaged ((Y k).Q z)) (P.bottom (H.charge k)) D := by
  have hn := h.strict.tendsto_atTop.comp hj
  have ha := hs.axis hn hf
  obtain ⟨_,_,he⟩ := ha.decay hk ht hn
  have hg := (Y k).retained.grounded hn (Y k).point
  have hi : Invariant C (H.charge k) := .of_forall (point_fixed hn hg hk hr)
  have hm := magnetic h hν hS hp hj ht hV ho hi (ha.compare hk ht hn) he
  obtain ⟨D,hD⟩ := rotated (Y k).near (Y k).far (Y k).outer he ht hn
  obtain ⟨_,_,hα,_,_,hw⟩ := hs.inspect ht hn hh hc (H.positive k).le hd (H.simple k)
    hf hk (Y k).inner hr hD
  refine ⟨hm,D,hm.marks ((Delete.Exterior.lift hj).mono_left hV) hν hS hp ht (H.positive k)
    ⟨hD.positive,fun r s hs' hr' => (hD.test r s hs' hr').filter_mono hV⟩
    (.of_forall fun _ => ?_) hα (fun r s hs' hr' n hn' =>
      (hw r s hs' hr' n hn').filter_mono hV)⟩
  rw [Mixing.error_averaged]
  norm_num

theorem wall {n : ℕ} {L : ℝ} (hb : Bond.Recovers ν hS p)
    (hL : 0 < L) (hflow : Dose.Transport.Flow ν n L) (hu : P.bottom (H.charge k) ≤ 3) :
    WallTest (Unit.T ν) u (P.bottom (H.charge k)) := by
  obtain ⟨_,hm⟩ := (witness h hν hS hp hj ht hV ho hs hh hc hd hf hk hr).2
  exact hm.wall hb hν hp ht hL hflow h.strict.tendsto_atTop
    ((Delete.Exterior.lift hj).mono_left hV) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
