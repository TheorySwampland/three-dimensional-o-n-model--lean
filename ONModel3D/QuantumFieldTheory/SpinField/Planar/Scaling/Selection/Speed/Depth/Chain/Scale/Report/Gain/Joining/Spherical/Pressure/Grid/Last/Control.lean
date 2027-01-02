module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Last
import Mathlib.Tactic.Positivity

/-! Terminal control for the actual pressure functional. The mesh-dependent
cost uses only the last mesh and a common bound on its table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last

open Finset Reference Translation.Vacuum Atlas Pressure.Geometry
open Acceleration.Scalar (Hull embed test test_embed test_norm)
open Network Network.Flow
open Spherical.Projection.Registration (Model complexify)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {κ E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Frame κ} {M : Model F}
    {k : ℕ} {p B R C L : ℝ}

local notation "W₀" => Spherical.Projection.Carrier.Common E
local notation "V₀" => Body n ha (Spherical.Projection.Carrier.Common E)
local notation "ρ" => (1/(n:ℝ))

set_option maxHeartbeats 510000
set_option synthInstance.maxHeartbeats 140000
variable (M : Model F) (T : Table.Map Graph) (b : ℕ) (p : ℝ) (k : ℕ)

open Spherical.Projection.Polarity (neg)
open Grid.Orbit.Sign (action Total)
open Reference.Tuning

theorem control {hb : 0 < b} (hp : 0 ≤ p) (hT : ‖T‖ ≤ B)
    (hs : Convolution.Symmetric M ρ T)
    (h₀ : Convolution.read M ρ T hs 1 = 1)
    (ht : ∀ x, N.eval _ (neg x) T = N.eval _ x T)
    {f : Spherical.Projection.Carrier.Common E ≃ₗᵢ[ℝ] Spherical.Projection.Carrier.Common E}
    (hf : Total f) {D : ℝ} {x : Record n ha (Spherical.Projection.Carrier.Common E)}
    (hx : Reading.Measures x hb p D k (Convolution.read M ρ T hs))
    (he : x.sign = action n ha f)
    (hr : 0 < R) (hu : 5*R ≤ 1) (hv : price n ha B * (5*R) * Real.exp 1 ≤ 1)
    (d : ℕ) (hd : 1 ≤ (d:ℝ)*R)
    (hc : Cauchy.price R (3/2*R) ≤ C) (hl : 3 ≤ L) :
    Terminal.Control (polynomial M T b p k) (embed (V₀)) x.layer.Z x.layer.sign
      R R C L (x.layer.count+d) := by
  have h₁ := real M T b p k hs h₀ hx
  have hn : 0 < x.layer.count+d := Nat.add_pos_left x.layer.positive d
  have hL : 2*(3/2*R)/R ≤ L := by
    rw [← mul_assoc,show (2:ℝ)*(3/2) = 3 by norm_num,mul_div_cancel_right₀ _ hr.ne']
    exact hl
  refine ⟨hr,hn,hr.le,?_,?_,fun y _ => h₁ y,?_,
    even M T b p k f hf ht hs h₀ hx he,fun z _ => analytic M T b p k z,?_,hc,hL⟩
  · exact hd.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left _ _)) hr.le)
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [Acceleration.Scalar.embed_norm,one_mul]
  · have h := bound M T b p k hb hp hT (z := (0 : Hull (V₀))) (by simp)
    rw [norm_zero,mul_zero] at h
    have hz := sub_eq_zero.mp (norm_le_zero_iff.mp h)
    apply Complex.ofReal_injective
    rw [← h₁,map_zero,hz,Complex.ofReal_one]
  intro z hz
  refine (mul_le_mul_of_nonneg_right (bound M T b p k hb hp hT (hz.trans hu))
    (Real.exp_pos _).le).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (price_nonneg _ _ ((norm_nonneg _).trans hT)))
    (Real.exp_pos _).le).trans hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last
end
