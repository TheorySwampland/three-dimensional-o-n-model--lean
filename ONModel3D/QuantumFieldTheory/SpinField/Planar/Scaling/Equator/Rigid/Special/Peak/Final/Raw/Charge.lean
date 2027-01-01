module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Multiplier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single estimate on fixed, frozen, admissible multipliers is
sufficient for all differentiated probes on the patch. -/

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

def FixedBound (P : Tile) (F : Frame) (w : Window) (B : ℝ) (q : Point 2) (A : ℝ) :=
  ∀ i, ∀ g : Point 2 →ᵇ ℝ, Moment.Test B q g →
    ∀ J, Suitable F B P.originAt J →
    ∀ x : Point 2, ‖x‖ ≤ 1 → Leibniz.Bounded
      (fun y => Moment.readWeighted F w (lengthLog P.t P.s (P.source y) P.u) g J i) x 6 A

def FixedSmooth (P : Tile) (F : Frame) (w : Window) :=
  ∀ i, ∀ g : Point 2 →ᵇ ℝ, ∀ J, ContDiff ℝ ∞
    (fun y => Moment.readWeighted F w (lengthLog P.t P.s (P.source y) P.u) g J i)

def AmplitudeBound (P : Tile) (W : Point 2 → ℝ) (C : ℝ) :=
  ∀ i, ContDiff ℝ ∞ (P.amplitude W i) ∧ ∀ x : Point 2, ‖x‖ ≤ 1 →
    Leibniz.Bounded (P.amplitude W i) x 6 C

namespace Reader

variable {R : Family} {D : ℝ}

theorem observe_bound (hs : FixedSmooth P F w) (hb : FixedBound P F w B q A)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hp : 0 < P.s) (hε : 0 < ε)
    (hx : ‖x‖ ≤ 1) (hg : Controlled (Suitable F B P.originAt) (P.gate F ε) x 6 C)
    (i : Fin 3) (g : Point 2 →ᵇ ℝ) (ht : Moment.Test B q g) :
    ContDiff ℝ ∞ (fun y => P.observe F w ε i y g) ∧
      Leibniz.Bounded (fun y => P.observe F w ε i y g) x 6 (2^6*(C*(A+A))) := by
  have hu : Leibniz.Smooth (box (F.extent w.L)) (P.gate F ε) :=
    fun z _ => gate_smooth P F hp hε z
  have hv : Leibniz.Smooth (box (F.extent w.L)) (P.legs F w i g) :=
    Leibniz.smooth_of_fixed fun J => by rw [fixed_eq]; exact hs i g J
  rw [← pairing_eq]
  refine ⟨Leibniz.smooth_pairing hu hv,?_⟩
  intro n hn V hV
  have hg' : Controlled (Suitable F B P.originAt) (P.gate F ε) x n C :=
    fun j hj => hg j (hj.trans hn)
  have hp' : Priced (Suitable F B P.originAt) (box (F.extent w.L))
      (P.legs F w i g) x n A := by
    intro J hJ j hj D hD
    rw [fixed_eq]
    exact hb i g ht J hJ x hx j (hj.trans hn) D hD
  exact (Leibniz.combine hC hg' hu hp' hv V hV).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity))

theorem charge (r : Reader P F w ε W R)
    (hs : FixedSmooth P F w) (hb : FixedBound P F w B q A)
    (ha : AmplitudeBound P W D) (hA : 0 ≤ A) (hC : 0 ≤ C) (hp : 0 < P.s) (hε : 0 < ε)
    (hg : ∀ x : Point 2, ‖x‖ ≤ 1 →
      Controlled (Suitable F B P.originAt) (P.gate F ε) x 6 C)
    (i : Fin 3) (x : Point 2) (hx : ‖x‖ ≤ 1)
    (g : Point 2 →ᵇ ℝ) (ht : Moment.Test B q g) :
    |jet (R i) 6 x g| ≤ 2^6*(D*(2^6*(C*(A+A)))) := by
  obtain ⟨hm,hv⟩ := observe_bound hs hb hA hC hp hε hx (hg x hx) i g ht
  rw [jet_apply (r.smooth i)]
  simp only [r.value]
  exact ((ha i).2 x hx).mul (ha i).1 hm hv (directions 6) fun j => (directions_one 6 j).le

end Reader

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
