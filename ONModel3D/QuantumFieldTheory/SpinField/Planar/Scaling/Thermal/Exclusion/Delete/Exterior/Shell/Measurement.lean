module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Construct

/-! Only separated configurations in the transition region require
samples. The explicit special conformal kernel supplies every bound
on the inserted polarization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff
open QFTInfra.Foundation QFTInfra.CFT
open Stress.WardFlux (specialField special_smooth)
open MeasureTheory
open Motion (Start Sample Variation Endpoint Plates UnitStep)
open Selection.Threshold (Fiber band)
open Detection.Mixing (distance factor factor_pos Priced Local PositivePlane RegularHeat)
open Detection.Positive.Cross (Frame)
open Stress.Fixed (Observable)

variable {ι : Type*} {l : Filter ι} {X : ι → Observable} {r p N : ι → ℕ}
    {P : Fiber} [CompleteSpace P.E] {C : Frame P l} {S : Motion P} {M L ρ t : ℝ}
    {G : Slots → ℝ → ℝ}

structure Measurements (l : Filter ι) (X : ι → Observable) (r : ι → ℕ)
    (ρ M L : ℝ) (G : Slots → ℝ → ℝ) : Prop where
  start : ∀ s, Valid s → Start l X r (Packing.sites s) M L (G s 0)
  sample : ∃ R ≥ (0:ℝ), ∀ s, Valid s → ∀ t ∈ Set.Icc (0:ℝ) 1,
    Sample l X r (Packing.sites s) M R (G s t)
  ward : Ward ρ G

theorem Measurements.variation {δ : ℝ} (h : Measurements l X r ρ M L G)
    (ha : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s : Slots,
      Packing.Active area fraction δ s (kernel (Packing.sites s) ρ t)) :
    Variation l area X r fraction δ M L (extend G) := by
  obtain ⟨R,hR,hr⟩ := h.sample
  refine ⟨fun s hs he => ?_,⟨R,hR,fun s hs t ht he => ?_⟩,
    fun s hs t ht => h.ward.step (ha t ht s) hs ht⟩
  · have hi : Inside s := Classical.byContradiction fun hn => he (ite_eq_right hn)
    rw [extend_eq hi]
    exact h.start s ⟨hs,hi⟩
  have hi : Inside s := Classical.byContradiction fun hn => he (ite_eq_right hn)
  rw [extend_eq hi]
  exact hr s ⟨hs,hi⟩ t ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
