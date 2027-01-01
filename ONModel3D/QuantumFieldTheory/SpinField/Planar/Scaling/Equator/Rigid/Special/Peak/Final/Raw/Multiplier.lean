module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A gate on a regular patch admits the frozen weight bound
simultaneously at every order used by the diagonal pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Critical NonGaussian Stress.Fixed
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (cut_one cut_zero cut_smooth)
open scoped BoundedContinuousFunction ContDiff

variable {F : Frame} {w : Window} {P : Tile} {L : ℝ} {q : Point 2}
    {W : Point 2 → ℝ} {ε : ℝ}

open Source.Gate (width width_pos origin)
open Final.Moment (Suitable depth)
open Leibniz (Controlled Priced)

namespace Tile

def originAt (P : Tile) := origin P.s P.u P.center

def gate (P : Tile) (F : Frame) (ε : ℝ) (z : Site) (x : Point 2) :=
  gateAt F P.t P.s P.u ε (P.source x) z

theorem gate_smooth (P : Tile) (F : Frame) (hs : 0 < P.s) (hε : 0 < ε) (z : Site) :
    ContDiff ℝ ∞ (P.gate F ε z) :=
  Source.Gate.regular hs hε P.t P.u P.side P.center (F.position z)

theorem gate_uniform :
    ∃ C ≥ (0:ℝ), ∀ {P B}, Patch P B →
      B = Source.Gate.scale P.t P.s P.u P.center →
      ∀ F : Frame, ∀ ε > (0:ℝ), ∀ x : Point 2, ‖x‖ ≤ 1 →
        Controlled (Suitable F B P.originAt) (P.gate F ε) x 6 C := by
  obtain ⟨C,hC,h⟩ := Source.Gate.result
  have hp := zero_le_one.trans hC
  refine ⟨C*4096,by positivity,?_⟩
  intro P B e hs F ε hε x hx j hj V hV
  obtain ⟨J,K,hj,hk,he⟩ := h F (t := P.t) (x₀ := P.center) (v₀ := x)
    e.positive e.curve hε e.time.1 (e.angle hx) (e.u_bound hs) j hj V hV
  obtain ⟨H,G,hH,hG,hr⟩ := freeze e.unit (e.threshold hs hx) hj hk
  refine ⟨H,G,Or.inl hH,Or.inr hG,fun z => ?_⟩
  exact (he z).trans (by rw [hr,mul_assoc])

def legs (P : Tile) (F : Frame) (w : Window) (i : Fin 3)
    (g : Point 2 → ℝ) (z : Site) (x : Point 2) :=
  Source.Insertion.coefficient F w.a w.L i z * F.response w.u w.v z (cut w.f)
    (lengthLog P.t P.s (P.source x) P.u) g

theorem fixed_eq (P : Tile) (F : Frame) (w : Window) (i : Fin 3)
    (g : Point 2 → ℝ) (J : Site → ℝ) :
    Leibniz.fixed (box (F.extent w.L)) J (P.legs F w i g) =
      fun x => Moment.readWeighted F w (lengthLog P.t P.s (P.source x) P.u) g J i := by
  funext x
  simp only [Leibniz.fixed,legs,Moment.readWeighted,mul_assoc]

theorem pairing_eq (P : Tile) (F : Frame) (w : Window) (i : Fin 3)
    (g : Point 2 → ℝ) (ε : ℝ) :
    Leibniz.pairing (box (F.extent w.L)) (P.gate F ε) (P.legs F w i g) =
      fun x => P.observe F w ε i x g := by
  funext x
  simp only [Leibniz.pairing,legs,gate,observe,Moment.readWeighted,mul_assoc]

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
