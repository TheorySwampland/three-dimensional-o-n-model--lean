module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Assembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The localized, gated estimate in physical coordinates. The regularizing
sensor width does not appear in the resulting charge. -/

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

def loss (P : Tile) (B : ℝ) := (1+B/(P.side*P.speed))^(1/8:ℝ)

def portion (P : Tile) (F : Frame) (w : Window) (ε : ℝ) (W : Point 2 → ℝ) :=
  fun x => cut (1/32) x * reading F w P.t P.s P.u ε P.h W (P.source x)

theorem Reader.response {R : Family} (r : Reader P F w ε W R) (i : Fin 3) :
    Axis.Operator.Response (jet (R i)) :=
  jet_response (r.smooth i) fun _ hx => r.supported i
    ((by norm_num : (1:ℝ)/8 ≤ 1).trans hx.le)

theorem Reader.bound {R : Family} (r : Reader P F w ε W R)
    (e : Regular P B L q) (hs : Clear P W) (hC : 1 ≤ C) (hc : TestBound L C)
    (h : ∀ i : Fin 3, ∀ z : Point 2, ‖z‖ ≤ 1 → ∀ g : Point 2 →ᵇ ℝ,
      Moment.Test B q g → |jet (R i) 6 z g| ≤ A) :
    |∫ x, P.portion F w ε W x| ≤ 3*(8*A*P.toll B C/P.factor) := by
  unfold portion
  rw [r.integral e hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => e.price hC hc (r.response i) (h i)).trans_eq ?_
  simp

theorem local_bound :
    ∃ C > (0:ℝ), ∀ {P B}, Patch P B → B = Source.Gate.scale P.t P.s P.u P.center →
      ∀ {F : Frame} {w : Window}, IsFreeBoundaryState betaChi F.ν → 0 < F.ρ →
        IsBoundedObservable F.A → 0 < w.f → ∀ {ε : ℝ}, 0 < ε →
      ∀ {W A D}, Clear P W → 0 ≤ A → FixedBound P F w B (Patch.mark P B) A →
      AmplitudeBound P W D →
      |∫ x, P.portion F w ε W x| ≤ C*D*A*P.loss B/P.factor := by
  obtain ⟨L,_,hl⟩ := Patch.regular
  obtain ⟨C,hC,hc⟩ := test_bound L
  obtain ⟨G,hG,hg⟩ := gate_uniform
  have ht := zero_lt_one.trans_le hC
  refine ⟨3*8*2^6*(2^6*((G+1)*2))*(2*C),by positivity,?_⟩
  intro P B e hs F w hν hρ ha hf ε hε W A D hw hA hb hD
  obtain ⟨R,r⟩ := assembly hν hρ ha hf e.curve hε (fun i => (hD i).1)
  have h₀ := fixed_regular hν hρ ha hf e.curve
  have h₁ : 0 ≤ D := ((hD 0).2 0 (by simp)).nonneg
  have hp := hl e
  have hv := r.bound hp hw hC hc
    (r.charge h₀ hb hD hA hG e.curve hε (hg e hs F ε hε))
  refine hv.trans ?_
  have hu := hp.factor_pos
  have hh : 0 < P.loss B := by
    have hs := e.positive
    have hb := e.unit
    have hf := e.fast
    unfold loss
    positivity
  change 3*(8*_*(2*C*P.loss B)/P.factor) ≤ _
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hu.le
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg ht.le h₁) hA) hh.le]

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
