module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Resize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sensor.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The gain for two physical sensor widths is uniform in the chord gate. -/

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

def aperture (P : Tile) := max (P.width/(P.side*P.speed)) P.h

theorem local_comparison :
    ∃ C > (0:ℝ), ∀ {P B}, Patch P B → B = Source.Gate.scale P.t P.s P.u P.center →
      ∀ {F : Frame} {w : Window}, IsFreeBoundaryState betaChi F.ν → 0 < F.ρ →
        IsBoundedObservable F.A → 0 < w.f → ∀ {ε : ℝ}, 0 < ε →
      ∀ {W A D}, Clear P W → 0 ≤ A → FixedBound P F w B (Patch.mark P B) A →
      AmplitudeBound P W D →
      ∀ {h}, h ∈ Ioc (0:ℝ) P.h →
      |(∫ x, P.portion F w ε W x) - ∫ x, (P.resize h).portion F w ε W x| ≤
        C*D*A*P.loss B/P.factor * P.aperture^(7/8:ℝ) := by
  obtain ⟨L,hL,hl⟩ := Patch.regular
  obtain ⟨C,hC,hc⟩ := compare_sensor L hL
  obtain ⟨G,hG,hg⟩ := gate_uniform
  have ht := zero_lt_one.trans_le hC
  refine ⟨3*8*2^6*(2^6*((G+1)*2))*C,by positivity,?_⟩
  intro P B e hs F w hν hρ ha hf ε hε W A D hw hA hb hD h hh
  obtain ⟨R,r⟩ := assembly hν hρ ha hf e.curve hε (fun i => (hD i).1)
  have h₀ := fixed_regular hν hρ ha hf e.curve
  have h₁ : 0 ≤ D := ((hD 0).2 0 (by simp)).nonneg
  have hp := hl e
  have hq := hl (resize_patch e hh)
  have hv := hc B e.unit _ P (P.resize h) hp hq rfl rfl rfl rfl rfl rfl
    e.scale rfl (resize_width e hh.2)
  rw [show max P.h (P.resize h).h = P.h from max_eq_left hh.2] at hv
  have hu := hp.factor_pos
  have hloss : 0 < P.loss B := by
    have hs := e.positive
    have hb := e.unit
    have hf := e.fast
    unfold loss
    positivity
  have hap : 0 < P.aperture^(7/8:ℝ) :=
    Real.rpow_pos_of_pos (e.sensor.1.trans_le (le_max_right ..)) _
  have ht' := mul_pos (mul_pos ht hap) hloss
  refine (r.resize_bound hp hq hh.2 hw ht' hv
    (r.charge h₀ hb hD hA hG e.curve hε (hg e hs F ε hε))).trans ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hu.le
  linarith only [mul_nonneg (mul_nonneg ht'.le h₁) hA]

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
