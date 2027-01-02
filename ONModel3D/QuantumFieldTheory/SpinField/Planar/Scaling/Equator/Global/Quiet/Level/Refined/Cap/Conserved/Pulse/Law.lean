module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Pulse.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Exterior.Global
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Express every constant-velocity Ward sum as one rotation-invariant linear condition on the radial state at a magnetic leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Pulse

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (frame_injective size_frame)
open Stress.Visible.Spin (Family)
open Stress.WardFlux (radialFactor)
open Stress.WardFlux.Single (localCharge Captures bell interior_bell)
open Flux (exterior)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Flow (Spectrum)
open Equator.Rigid (normalizedKernel)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ}
    {n k : ℕ} {m : Fin 2} {y : Config 2 (n+1)}
    {i : Fin (n+1)} {B : Tensor} {p : Point 2}
    {w : Space G Δ}
local notation "G₀" => magneticExtension (normalizedKernel Q)


def law (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (k : ℕ) (m : Fin 2) :
    Submodule ℝ (Space G Δ) where
  carrier := {w | ∀ {n : ℕ} (y : Config 2 (n+1)), Function.Injective y →
    (∀ i, y i ≠ 0) → ∀ a : ∀ i, Place y i, (∑ i, term G Δ k m (a i) w) = 0}
  zero_mem' := by
    intro n y _ _ a
    simp [term]
  add_mem' := by
    intro u v hu hv n y hy hn a
    have he := hu y hy hn a
    have hf := hv y hy hn a
    simp only [term,inner_add_left,mul_add,Finset.sum_add_distrib] at he hf ⊢
    rw [he,hf,add_zero]
  smul_mem' := by
    intro c u hu n y hy hn a
    rw [← mul_zero c,← hu y hy hn a,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [term,term,real_inner_smul_left]; ring

theorem spatial_law (hc : G.IsConformal (fun _ => Δ)) (hB : B.transpose * B = 1)
    (hw : w ∈ law G Δ k m) : spatial G Δ B w ∈ law G Δ k m := by
  intro n y hy hn a
  have ht := Ward.Spin.transpose hB
  have hn' (i) : (B.transpose.mulVec ∘ y) i ≠ 0 := by
    intro hi
    exact hn i (frame_injective ht (hi.trans (Matrix.mulVec_zero _).symm))
  have he := hw _ ((frame_injective ht).comp hy) hn' fun i => (a i).rotate ht
  simpa only [term_rotate _ hc,Matrix.transpose_transpose] using he

theorem normalize (k : ℕ) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    r^3 * r^(-(p+((k:ℝ)+2))) * (r^p * (r^k)) = r := by
  rw [← Real.rpow_natCast r k,← Real.rpow_add hr,← Real.rpow_natCast r 3,
    ← Real.rpow_add hr,← Real.rpow_add hr]
  rw [show ((3:ℕ):ℝ) + - (p+((k:ℝ)+2)) + (p+k) = 1 by push_cast;ring,Real.rpow_one]

variable {V : Family (Space G Δ)} (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

include hc hb in
theorem local_term (H : Flux.Slice G Δ ((k:ℝ)+2) V)
    (ha : Flux.Acts G Δ ((k:ℝ)+2) V m (fun _ => p) w)
    (hy : Function.Injective y) (a : Place y i) :
    term G Δ k m a w =
      localCharge (Flux.kernel G Δ ((k:ℝ)+2) V) (label m (n+1)) y (fun _ => p) a.cut := by
  have he := Flux.transport hc hb H (label m (n+1)) hy a.pos (y i) (Equiv.swap 0 i)
    a.center (U := fun _ => p) (W := fun _ => p) fun _ => rfl
  rw [a.moved] at he
  have hr := ha (label m n) a.good
  rw [label_cons] at hr
  let d := ((n+1:ℕ):ℝ)*Δ
  have hs := size_pos Δ a.good
  refine mul_left_cancel₀ (show a.scale^3 * a.scale^(-(d+((k:ℝ)+2))) ≠ 0 from
    mul_ne_zero (pow_ne_zero _ a.pos.ne') (Real.rpow_pos_of_pos a.pos _).ne') ?_
  refine Eq.trans ?_ he
  rw [term,hr,radialFactor]
  change _ * (_ * (_ * (Stress.Insertion.Radial.size Δ a.point * ((Stress.Insertion.Radial.size Δ a.point)⁻¹ * _)))) = _
  rw [mul_inv_cancel_left₀ hs.ne',← mul_assoc (a.scale^d),← mul_assoc,normalize k d a.pos]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Pulse
end
