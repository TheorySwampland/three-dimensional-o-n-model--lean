module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Decay

/-! Use the same charged pair and ultrafilter to identify the
annular magnetic laws, the gap and the common phase scaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase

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
  {V : Ultrafilter (ℝ × ℕ × ι)} {A : Frame P (U : Filter ι)} {G : Motion P} {J : ℕ} {B Δ : ℝ}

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

theorem witness
    (hz : Samples h A G (P.ground (H.charge k)) (Y k).K (P.bottom (H.charge k)) Δ) :
    Exclusion.Magnetic (V : Filter _) (fun z => j z.2.2) (fun z => averaged ((Y k).Q z)) h ∧
    (∃ D, Marks (V : Filter _) (fun z => u (j z.2.2))
      (fun z => averaged ((Y k).Q z)) (P.bottom (H.charge k)) D) ∧
    (∃ α D, P.bottom (H.charge k) < α ∧
      Detection.Decay (V : Filter _) (fun z => u (j z.2.2))
        (fun z => averaged ((Y k).Q z)) α (P.bottom (H.charge k)) D) ∧
    Dose.Uniform.Stable h (fun z => j z.2.2) (fun z => averaged ((Y k).Q z)) (V : Filter _) Δ := by
  obtain ⟨hm,hb,hg⟩ := Average.witness_decay h hν hS hp hj ht hV ho hs hh hc hd hf hk hr
  have hn := h.strict.tendsto_atTop.comp hj
  have hu := (hs.axis hn hf).compare hk ht hn
  have he := Wall.Separation.Distance.uniform hn ((Y k).near.averaged (Delete.Exterior.lift hn))
    (Delete.Exterior.represented_near (Y k).inner) (Delete.Exterior.represented (Y k).outer)
    (hu.projected hn)
  exact ⟨hm,hb,hg,fun r g => (stable h hS hj (Y k) hk he hz r g).mono_left hV⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase
end
