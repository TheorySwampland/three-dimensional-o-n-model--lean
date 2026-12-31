module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Moment
import Mathlib.Tactic.Positivity

/-! Average a controlled shift representation and its small residual separately. The residual norm does not increase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Tier (Route Slim lo)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {P : Precision} {i j k n s N I : ℕ} {c d D : ℝ}
    {m : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {p' q' : Letters A}
    {hp' : ∀ S x, 0 < entries p' S x} {hq' : ∀ S x, 0 < entries q' S x}
    {f f' g g' : ∀ i, Word A i → ℝ} {b : ℝ}
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Symmetric Respects average)
variable {hh : Homogeneous p} {X Y : Hilbert p} {β : Group3 →* Equiv.Perm A} {ε ξ : ℝ}

theorem NormLE.project (hx : NormLE p k ε X) (hk : 1 ≤ k)
    (hK : Respects β K) (hs : Symmetric β p) :
    NormLE p k ε (hs.projection hK X) := by
  let U := hs.action hK
  have h (a : Group3) : NormLE p k ε (U.operator a⁻¹ X) :=
    ⟨(hx.1.comp_measurePreserving (U.preserves _)).ae_eq (U.operator_ae _ X).symm,
      (U.operator_lp _ X _).trans_le hx.2⟩
  have ht := Tier.lp_smul (NormLE.sum univ hk (fun a _ => h a)) (Fintype.card Group3:ℝ)⁻¹
  rw [card_univ,abs_of_pos (by positivity),inv_mul_cancel_left₀ (by positivity)] at ht
  rw [hs.project]
  exact ht

theorem ApproxShifts.layer (hx : ApproxShifts hh hp (2*k) d D ε X)
    (hk : 1 ≤ k) (hd : 0 < d) :
    ∃ Y, Couple.Shifts hh (2*k) (d/2) (D*exp d*(1-exp (-(d/2)))⁻¹) Y ∧
      NormLE p (2*k) ε (X-Y) := by
  obtain ⟨a,B,hB,h⟩ := hx
  obtain ⟨c,b,hb,he⟩ := shifts_flow hk hd hB hh
  refine ⟨_,⟨a+c,b,hb,?_⟩,h⟩
  rw [he,add_smul,add_assoc]

theorem ApproxShifts.of_layers (hp : ∀ S x, 0 < entries p S x)
    (hk : 2 ≤ k) (hd : 0 < d)
    (hy : Couple.Shifts hh k d D Y) (he : NormLE p k ε (X-Y)) :
    ApproxShifts hh hp k d (2*D) ε X := by
  obtain ⟨c,b,hb,rfl⟩ := hy
  exact ⟨c,fun u => summed p (b u),fun u => slim_layers hp hk hd (hb u),he⟩

theorem ApproxShifts.project (hx : ApproxShifts hh hp (2*k) d D ε X)
    (hk : 1 ≤ k) (hd : 0 < d) (hK : Respects β K) (hs : Symmetric β p) :
    ApproxShifts hh hp (2*k) (d/2) (2*(D*exp d*(1-exp (-(d/2)))⁻¹)) ε
      (hs.projection hK X) := by
  obtain ⟨Y,hy,he⟩ := hx.layer hk hd
  have ht := he.project (by omega) hK hs
  rw [map_sub] at ht
  exact of_layers hp (by omega) (half_pos hd) (hs.project_shifts hK hp hk (half_pos hd) hy) ht

theorem ApproxShifts.lower (hx : ApproxShifts hh hp k d D ε X)
    (hk : 1 ≤ k) (hj : j ≤ k) : ApproxShifts hh hp j d D ε X := by
  obtain ⟨a,B,hB,h⟩ := hx
  exact ⟨a,B,fun u => slim_lower (hB u) hk hj,lp_exponent hj h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
