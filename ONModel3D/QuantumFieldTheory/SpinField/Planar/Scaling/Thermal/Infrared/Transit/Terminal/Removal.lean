module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Packet.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Removal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Removal

/-! On a fixed thermal row remove the replica with nonpositive surplus.
Only a neutral subpacket leaves an observation on the other sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Filter NonGaussian QFTInfra.Foundation Collision
open Collision.Odd hiding ReadyAt
open Collision.Replica hiding price
open Collision.Ring (Stack Gauge)
open Free (Legs)
open Gate (pack)
open scoped Topology
open Stress.Fusion.Odd (back Removal back_eq toll_eq)
open Length.Return (Path)
open Length.Return.Odd (ReadyAt)

variable {ν : Path} {z : UnitFn} {Γ : Gauge} {δ u ε L H C M T η : ℝ}
    {S : Stack}

theorem removal (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hL : H ≤ L)
    (hu : 0 < u) (hδ : δ ≤ ε) :
    ∀ᶠ n in Γ.net, ∀ {P N}, Target n H L d P N →
      Removal n d P N δ u (Γ.rate u) (price d T * (Γ.rate ε / Γ.rate u))
        (foldedAt S (ν n) z n Γ L P N) := by
  filter_upwards [Budget.neutral h d hL hu, Budget.excess h d hL hu,
    Packet.separated_link h.control hu] with n hn he hl P N ht A B X Y ha hx hp hq hy hr
  have hf := (ha.mono hδ).gate (hx.mono hδ)
  have hp' : (back A).length + X.length + P.length ≤ d := by simpa only [back,List.length_map] using hp
  have hq' : (back B).length + Y.length + N.length ≤ d := by simpa only [back,List.length_map] using hq
  have hu' := Γ.pos hu
  rcases hr.eq_or_lt with heq | hlt
  · have hg := (ha.mono hδ).gate (hx.mono hδ).rev
    have hb := hn ht hf hg hp' hq' heq
    rw [back_eq, show (back B).length = B.length by simp only [back,List.length_map],
      toll_eq hy hu'] at hb
    have hs := Packet.site_bound (h.control.free n) hu heq
      (fun i hi j hj => hl i j (hx.cross i hi j hj))
    rw [ite_eq_left heq, add_mul]
    have hh := (abs_sub_abs_le_abs_sub _ _).trans hb
    rw [abs_mul] at hh
    refine (sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  · have hb := he ht hf hp' hq' hlt
    rw [show (back B).length = B.length by simp only [back,List.length_map],toll_eq hy hu'] at hb
    rw [ite_eq_right hlt.ne,add_zero]
    exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
