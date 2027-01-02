module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Internal

/-! The terminal partition is even before any restrictions on the body.
Changing all letters at once is the sign of their pooled normal measure. -/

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

variable (f : Spherical.Projection.Carrier.Common E ≃ₗᵢ[ℝ] Spherical.Projection.Carrier.Common E)
    (hf : Total f) (ht : ∀ x, N.eval _ (neg x) T = N.eval _ x T)

include hf in
theorem send_sign (i : Finset (Cell n)) (v : V₀) :
    send ha b p k i (action n ha f v) = neg (send ha b p k i v) := by
  rw [send,Spherical.Projection.Carrier.scale,_root_.smul_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,Grid.Orbit.Sign.apply,
    hf _,map_smul]

include hf ht in
theorem term_sign (t : Finset (Finset (Cell n))) (v : V₀) :
    term M T b p k t (embed _ (action n ha f v)) =
      term M T b p k t (embed _ v) := by
  by_cases h : t.Nonempty
  · let : Nonempty ↥t := h.to_subtype
    rw [term,dite_eq_left h,term,dite_eq_left h,coefficient_read,coefficient_read]
    simp_rw [send_sign b p k f hf _ v]
    rw [← Convolution.neg_collect,ht]
  rw [term,dite_eq_right h,term,dite_eq_right h]

include hf ht in
theorem even (hs : Convolution.Symmetric M ρ T)
    (h₀ : Convolution.read M ρ T hs 1 = 1) {D : ℝ} {hb : 0 < b}
    {x : Record n ha (Spherical.Projection.Carrier.Common E)}
    (hx : Reading.Measures x hb p D k (Convolution.read M ρ T hs))
    (he : x.sign = action n ha f) (v : V₀) :
    x.layer.Z (x.sign v) = x.layer.Z v := by
  apply Complex.ofReal_injective
  rw [← real M T b p k hs h₀ hx,← real M T b p k hs h₀ hx,he]
  exact sum_congr rfl fun t _ => term_sign M T b p k f hf ht t v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last
end
