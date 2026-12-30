module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slot.Collar
import Mathlib.Tactic.Linarith

/-! From the exterior charge of the inner cluster to the full
hierarchy of moving insertions. The charge cancels the variation
of the label at the intermediate plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

open Thermal.Exclusion.Delete.Exterior hiding cut
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Entry Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready chart)
open Window (point centre extent budget probes)
open Packing (sites)

variable {ρ D L e : ℝ} {s : Slots}

open Thermal.Exclusion.Delete.Exterior.Shell (region velocity)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (agreement inner_fixed shear)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow renaming work → shearWork
open Planar.Stress (Tensor)
open Planar.Stress.Fixed (contraction)
open scoped ContDiff

variable {y : Point 2}

open Thermal.Exclusion.Detection.Mixing (distance borel)
open Thermal.Exclusion.Detection
open Flux (charge enlarge)

/-- The two variations cancel for a specific plane and configuration. -/
def Balance (a d : ℝ) (η : Fin n → Mark) (z : Config 2 n) (x w : H) : Prop :=
  charge (E.response (a/4) η z x) (velocity a) (enlarge d) + E.mixed (a/4) η z w = 0

def Varies (ρ : ℝ) (x : H) : Prop :=
  ∀ s, Valid s → ∀ t ∈ Set.Icc (0:ℝ) 1,
    ∃ w, HasDerivAt (Contour.wave E.J E.l E.p (ρ*E.b) x) w t ∧
      E.Balance (ρ*E.b) (8192*E.b) (labels s) (centre E.b s ρ t)
        (Contour.wave E.J E.l E.p (ρ*E.b) x t) w

omit [CompleteSpace P.E] [CompleteSpace H] in
theorem slot_gap (hρ : 2^32 < ρ) : 2^14*(8192*E.b) < ρ*E.b/4 := by
  linarith only [mul_lt_mul_of_pos_right hρ E.positive,E.positive]

theorem path_inserts (hρ : 2^32 < ρ) (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, Ready ρ t)
    (hv : E.Varies ρ x) : Inserts Shell.insertCost ρ (Flow.cut (E.path ρ x)) := by
  refine Flow.inserts.choose_spec.2 ρ (by linarith only [hρ]) hr _ ?_
  intro s hs _ t ht
  have h := hr t ht
  obtain ⟨w,hw,he⟩ := hv s hs t ht
  refine ⟨_,E.slotted hρ h hs x,E.path_deriv hρ h hs hw ?_⟩
  have hb := E.positive
  have ho (i : Fin s.length) : ‖centre E.b s ρ t i‖ < 8192*E.b := by
    linarith only [(Window.centre_norm hb h hs i).2,hb]
  have hm := E.shell_action (d := 8192*E.b) (E.centre_clear hρ h hs) (E.slot_motion h hs) (E.slot_ends h hs)
    (by linarith only [hb]) (by linarith only [hb]) ho
    (by linarith only [hb,E.slot_gap hρ]) (Contour.wave E.J E.l E.p (ρ*E.b) x t)
  dsimp only
  unfold Balance at he
  rw [← hm,add_assoc,he,add_zero]

theorem contour {k : ℕ} (hk : 2^32 < Mixing.factor k)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, Ready (Mixing.factor k) t)
    (hv : E.Varies (Mixing.factor k) x) (z : P.E)
    (hz : Contour.wave E.J E.l E.p (Mixing.factor k*E.b) x 1 =
      E.p (Mixing.factor k*E.b-Mixing.factor k*E.b/4) (E.j z))
    (hx : ‖Contour.wave E.J E.l E.p (Mixing.factor k*E.b) x 0‖ ≤ L) :
    ∃ G : Slots → ℝ → ℝ,
      Shell.Contour ↑u E.X E.r (Mixing.factor k) (budget E.M) L G ∧
      Tendsto (fun i => ⟪borel (distance (E.r i) k) (E.X i),E.C.lift i z⟫_ℝ)
        u (𝓝 (G [] 1)) := by
  refine ⟨_,⟨?_,?_,Or.inr (E.path_inserts hk hr hv)⟩,E.endpoint hk x z hz⟩
  · exact fun _ hs => E.path_start hk (hr 0 ⟨le_rfl,zero_le_one⟩) hs hx
  · exact ⟨‖x‖,norm_nonneg _,fun _ hs t ht => E.path_bound hk (hr t ht) hs ht x⟩

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
