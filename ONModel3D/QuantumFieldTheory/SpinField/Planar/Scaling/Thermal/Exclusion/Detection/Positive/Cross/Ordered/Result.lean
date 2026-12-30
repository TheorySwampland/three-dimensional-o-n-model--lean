module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ordered.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Cubic

/-! The same preparation supplies the cubic obstruction and,
after the near phase comparison, the charged thermal test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ordered

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function Critical Uniqueness
open scoped Classical Topology
open Selection.Threshold (Fiber)
open NonGaussian (betaChi)
open Signed (Sector Label)
open Mixing (averaged RegularHeat Order)
open Delete.Exterior (limits Motion System PointField represented represented_near)
open Wall.Separation

variable {ι : Type} {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
  [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ι} {j : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {R : Label Γ → Requirement P (U : Filter ι) (u ∘ j)}
  {H : Sector P Γ} {k : Label Γ} {W : Ultrafilter ℕ}
  {A : Frame P (U : Filter ι)} {G : Motion P} {J : ℕ} {B : ℝ}
  {Y : H.Family (Ratio.frame A G) R}

variable (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
  (hS : IsRawField S) (hp : p ≠ 0) (hj : Tendsto j ↑U atTop)
  (hw : (W : Filter ℕ) ≤ atTop) (ho : H.Planes Y k h (inside U W))
  (ho' : H.Cuts Y k h (inside U W))
  (hs : System A G (u ∘ j) J B) (hh : RegularHeat P)
  (hd : Order P (H.charge k))
  (hc : ∀ a, G.Charge (H.charge a) (H.adjoint a))
  (he : ∀ a, H.adjoint a = H.charge (Block.opposite a))
  (hu : ∀ a, terminal (H.charge a) (G.terminal 1) = P.ground (H.charge a))

include h hν hS hp hj hw hs hh hd hc he hu

include ho in
theorem cubic (h₃ : P.bottom (H.charge k) = 3) : CubicTest ν S p Q := by
  have hx := sources h hν hS hp hj hw ho hs hh hd hc he hu
  rw [h₃] at hx
  exact ⟨u,h,ι,ℕ,↑U,↑W,j,_,inferInstance,inferInstance,hx⟩

include ho' in
theorem wall_of_cuts {n : ℕ} {L : ℝ} (hb : Bond.Recovers ν hS p)
    (hL : 0 < L) (hflow : Dose.Transport.Flow ν n L) (h₃ : P.bottom (H.charge k) ≤ 3) :
    WallTest (Unit.T ν) u (P.bottom (H.charge k)) :=
  (sources_of_cuts h hν hS hp hj hw ho' hs hh hd hc he hu).wall hb hν hp Current.bounded_twist
    hL hflow (H.positive k) h₃

include ho in
theorem wall {n : ℕ} {L : ℝ} (hb : Bond.Recovers ν hS p)
    (hL : 0 < L) (hflow : Dose.Transport.Flow ν n L) (h₃ : P.bottom (H.charge k) ≤ 3) :
    WallTest (Unit.T ν) u (P.bottom (H.charge k)) :=
  wall_of_cuts h hν hS hp hj hw (grid_cuts h hν hS hj hw ho) hs hh hd hc he hu hb hL hflow h₃

include ho in
theorem high (ht : ThermalInput ν S p hS)
    (hf : ∃ n L, 0 < L ∧ Dose.Transport.Flow ν n L) : 3 < P.bottom (H.charge k) := by
  obtain ⟨_,_,hL,hflow⟩ := hf
  exact lt_of_not_ge fun h₃ => ht.exclude hν hp h
    (wall h hν hS hp hj hw ho hs hh hd hc he hu ht.bond hL hflow h₃)

include ho' in
theorem charged_of_cuts {Δ : ℝ}
    (hz : Phase.Samples h A G (P.ground (H.charge k)) (Y k).K (P.bottom (H.charge k)) Δ) :
    Dose.Recovery.Charged h Δ (P.bottom (H.charge k)) := by
  have ht := Current.bounded_twist
  have hn := h.strict.tendsto_atTop.comp hj
  have hf := Primary.forward Y hs hn hh hu hc he k
  have hk := Primary.point_field Y hs hn hh hu hc he k
  have hcmp := (hs.axis hn hf).compare hk ht hn
  have hv := Distance.uniform hn ((Y k).near.averaged (Delete.Exterior.lift hn))
    (represented_near (Y k).inner) (represented (Y k).outer) (hcmp.projected hn)
  refine ⟨H.positive k,ι,ℕ,↑U,↑W,j,_,inferInstance,inferInstance,
    sources_of_cuts h hν hS hp hj hw ho' hs hh hd hc he hu,fun r g => ?_⟩
  exact (Phase.stable h hS hj (Y k) hk hv hz r g).mono_left (refine_width hw)

include ho in
theorem charged {Δ : ℝ}
    (hz : Phase.Samples h A G (P.ground (H.charge k)) (Y k).K (P.bottom (H.charge k)) Δ) :
    Dose.Recovery.Charged h Δ (P.bottom (H.charge k)) :=
  charged_of_cuts h hν hS hp hj hw (grid_cuts h hν hS hj hw ho) hs hh hd hc he hu hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ordered
end
