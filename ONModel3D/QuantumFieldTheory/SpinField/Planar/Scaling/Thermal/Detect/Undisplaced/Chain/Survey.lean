module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Chain.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Chain.Sensor

/-! The surveys of a paired grid are ready and central. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain

section

variable {β : ℝ}

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation
open Stress.Fixed.Construction.Mesh.Chain.Variation

open Critical NonGaussian

namespace Layout
open Stress.Fixed.Construction.Mesh.Chain.Variation.Layout

variable {I : Type} {P : Plan} {S : Layout I} {N M : ℝ} {L j : ℕ}

variable [Fintype I]

theorem regular_of_ready (h : (Plan.Ready β P) N M L) (hs : S.Fits P M j)
    (hj : j ≤ 2) (ht : ∀ u, S.template u = none)
    (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ L) : S.Regular P L := by
  constructor
  · intro u
    rw [ht]
    exact h.signal_modest (hs u)
  · intro u a
    rw [ht]
    exact h.first_modest (hs u) (by omega) a
  · intro u a b
    rw [ht]
    exact h.second_modest (hs u) (by omega) a b
  · intro u b t hu
    rw [ht]
    exact h.signal_moderate (hs u) hj b hu
  · intro u a b t hu
    rw [ht]
    exact h.first_moderate (hs u) hj a b hu
  intro a t hu
  have he (r : ℝ) : (fun u => ((P.tuned (S.template u)).signalPath (S.entry u) a).val r) =
      fun u => (P.signalPath (S.entry u) a).val r := by
    funext u
    rw [ht]
    rfl
  rw [he t, he 0]
  exact h.comparison (S := S.entry) (fun i => (hs i).mono hj) hm a hu

theorem admissible (h : (Plan.Ready β P) N M L) (hs : S.Fits P M 0)
    (ht : ∀ u, S.template u = none) (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ L) :
    S.Admissible P L where
  base := regular_of_ready h hs (by decide) ht hm
  once i a _ ha := regular_of_ready h (hs.shift i a ha) (by decide) ht hm
  twice i a _ ha k b _ hb :=
    regular_of_ready h ((hs.shift i a ha).shift k b hb) (by decide) ht hm

variable {x : I → Point 2} {T : I × Fin 2 → Observable} {V : I → Chain.Label → Fin 2 → Observable}
    {w : WindowData x T V} {U : Acceleration w}

namespace Realizes
open Stress.Fixed.Construction.Mesh.Chain.Variation.Layout.Realizes

variable (hr : S.Realizes P U)

include hr

end Realizes

end Layout

end Variation

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open Critical NonGaussian QFTInfra.Foundation
open Chain.Variation Chain.Report

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (ω : Sample)
    (k : Nets.Label) (S : Finset Nets.Label)

variable {ν r ω k S} {D : ℝ} {L : ℕ}

theorem survey_ready (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0)
    (h : Chain.Report.Schedule β ν W N.k (N.length k.1) D L) (hv : ModestAt W N.k L)
    (hd : N.depth k.1 ≤ Real.exp (L : ℝ)) :
    (Chain.Variation.Plan.Ready β (N.surveyPlan W ν r ω k)) D (N.depth k.1) L := by
  refine ⟨h, hv, N.depth_one k.1, hd, ?_, ?_⟩
  · have hp := N.point_anchor ω k
    rw [ha, map_zero, sub_zero] at hp
    exact hp
  change 600 * (N.length k.1 * N.depth k.1) ≤ (r : ℝ)
  rw [Nets.depth, mul_div_cancel₀ _ (N.length_pos k.1).ne']
  have he : 102 * N.width ≤ (N.reach : ℝ) := Nat.le_ceil _
  have ht : 6 * (N.reach : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith only [N.width_four, he, ht]

theorem survey_central (hc : N.Comparable) (hr : 6 * N.reach ≤ r)
    (ha : N.anchor ω k = 0) (hs : S ⊆ N.enlarged ω k) (j : ↥S)
    (h : Chain.Report.Schedule β ν W N.k (N.length k.1) D L) (hv : ModestAt W N.k L)
    (hd : N.depth k.1 ≤ Real.exp (L : ℝ))
    (hm : (Fintype.card (↥S × Fin 2) : ℝ) ≤ (L : ℝ)) :
    Chain.Central (N.surveyAcceleration W ν r ω k S j) ν L :=
  (N.survey_realizes W ν r ω k S j).central (Chain.Variation.Layout.admissible
    ((Nets.survey_ready N) W hr ha h hv hd) (N.survey_fits W hc hs ν r j) (fun _ => rfl) hm)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
