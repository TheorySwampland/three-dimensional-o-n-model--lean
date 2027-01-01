module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Integrate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After paying the local logarithmic factors a positive exponent remains in both distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


theorem total (ht : 0 ≤ F.t) (hw : 0 < W.L)
    (hj : ∀ z, |J z| ≤ 1) (hr : depth c/(2*t) ≤ r)
    (hb : 0 < β) (hd : 2*β ≤ δ) (he : 4*β ≤ ε)
    (hX : 1 ≤ X) (hT : 1 ≤ t)
    (h : ∀ z, ‖F.position z‖ ≤ 4*W.L →
      Premise F W f ω c z a (scale (depth c) (depth (F.position z-c)) H (2*β)) X t δ ε)
    (i : Fin 3) :
    |∑ z ∈ box (F.extent W.L), J z * coefficient F W.a W.L i z * rest F W f ω z r| ≤
      charge β (gross X t * a^2 * H^2) * depth c ^ (-3-β) := by
  have hv := gross_nonneg hX hT
  refine integrate ht hw hj (by positivity) hb ?_ i
  intro z hz
  rw [← scale_power (depth_one _) (depth_one _)]
  exact residual (h z hz) hd (by linarith only [he]) (by positivity) hr

def centered (F : Frame) (W : Window) (f ω : Point 2 → ℝ) (J : Site → ℝ) (i : Fin 3) :=
  ∑ z ∈ box (F.extent W.L), J z * coefficient F W.a W.L i z *
    (F.pair W.u W.v z f ω - vacuum F z)

theorem split_centered (F : Frame) (W : Window) (f ω : Point 2 → ℝ) (J : Site → ℝ) (i : Fin 3)
    (r : ℝ) :
    centered F W f ω J i =
      (∑ z ∈ box (F.extent W.L), F.ringMoment (Near.cap F W r J) i z *
        Sparse.rawPair F W f ω z) +
      (∑ z ∈ box (F.extent W.L), J z * coefficient F W.a W.L i z * rest F W f ω z r) := by
  rw [centered,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Near.ring,rest]
  split <;> ring

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
