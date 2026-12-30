module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Action.Physical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Moving a plane derivative to a single energy test gives a bounded
linear functional of the input vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Law

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion Translation)
open UniqueCFT.Geometry.Pulse (plane)
open Thermal.Dose.Transport.Physical (Heats unitRadial radial)
open Equator.Peak.Wall.Width (output output_injective)
open WallFilter.Action (Acts Moves)
open Cone (Rate)
open Filter Set
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {M : Translation H} {x y z w : H} {a d e t : ℝ}
local notation "T" => unitRadial J l p

variable {L : Ladder (layer (unitRadial J l p))} {i j : Fin 3}

def covector (J : Conjugation H) (p : ℝ → H →L[ℂ] H) (z : H) : H →L[ℂ] ℂ :=
  (innerSL ℂ (J.push (p 1) z)).comp (J.push (p 1))

omit [CompleteSpace H] in
theorem pair_output (t : ℝ) (z x : H) :
    ⟪output J l p t z,output J l p t x⟫_ℂ = covector J p z x :=
  (l (Real.log (2*t))).inner_map_map _ _

omit [CompleteSpace H] in
theorem pair_separates (hh : Heats J l p) (h : covector J p (x-y) x = covector J p (x-y) y) :
    x = y := by
  have he := sub_eq_zero.mpr h
  rw [← map_sub,← pair_output (l := l) 1,inner_self_eq_zero] at he
  apply sub_eq_zero.mp
  apply output_injective hh 1
  rw [he,← Ray.plane_apply,map_zero]

def dualBlock (L : Ladder (layer T)) (i : Fin 3) (d : ℝ) (z : H) : H →L[ℂ] ℂ :=
  if i = 2 then covector J p (L.P d i z) else -covector J p (L.P d i z)

def Pairing (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (L : Ladder (layer (unitRadial J l p))) (t : ℝ) (i : Fin 3) (x y : H) : Prop :=
  ∀ {d z}, z ∈ layer (unitRadial J l p) d → t • ⟪output J l p t z,y⟫_ℂ = dualBlock L i d z x

theorem first (h : Acts M J l p L) (ht : 0 < t)
    (hx : Moves M (plane Complex.I) (output J l p t x) y) : Pairing J l p L t 0 x y := by
  intro d z hz
  rw [(h.first hz _ ht).skew hx,inner_smul_left_eq_smul,pair_output,smul_neg,
    smul_inv_smul₀ ht.ne',dualBlock,ite_eq_right (show (0 : Fin 3) ≠ 2 by decide),
    neg_apply]

theorem second (h : Acts M J l p L) (ht : 0 < t)
    (hx : Moves M (plane 1) (output J l p t x) y) : Pairing J l p L t 1 x y := by
  intro d z hz
  rw [(h.second hz _ ht).skew hx,inner_smul_left_eq_smul,pair_output,smul_neg,
    smul_inv_smul₀ ht.ne',dualBlock,ite_eq_right (show (1 : Fin 3) ≠ 2 by decide),
    neg_apply]

theorem normal_rate (hh : Heats J l p) (h : Acts M J l p L)
    (hz : z ∈ layer T d) (ht : 0 < t) :
    Rate p (output J l p t z) (-(t⁻¹ • output J l p t (L.P d 2 z))) := by
  have hn : Rate p (t^(-d) • output J l p t z)
      (-(t^(-(d+1))) • output J l p t (L.P d 2 z)) := by
    refine (h.normal hz t ht).tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Ray.heat_layer hh hz ht (le_of_lt hs)]
  have hc := hn.multiply (((t^(-d))⁻¹:ℝ):ℂ)
  rw [Complex.coe_smul,Complex.coe_smul,inv_smul_smul₀ (Real.rpow_pos_of_pos ht _).ne',
    neg_smul,smul_neg,smul_smul,← Real.rpow_neg ht.le,← Real.rpow_add ht,
    show - -d + -(d+1) = -1 by linarith,Real.rpow_neg_one] at hc
  exact hc

theorem normal (hh : Heats J l p) (h : Acts M J l p L) (ht : 0 < t)
    (hx : Rate p (output J l p t x) (-y)) : Pairing J l p L t 2 x y := by
  intro d z hz
  have he := (normal_rate hh h hz ht).symmetric hx (fun a ha => hh.symmetric _ ha.le)
  rw [inner_neg_left,inner_neg_right,neg_inj,inner_smul_left_eq_smul,pair_output] at he
  rw [he,smul_inv_smul₀ ht.ne',dualBlock,ite_eq_left rfl]

theorem single (hh : Heats J l p) (h : Acts M J l p L) (hx : x ∈ layer T d)
    (hz : z ∈ layer T e) (i : Fin 3) :
    dualBlock L i e z x = covector J p z (L.P d i x) := by
  have hc : Pairing J l p L 1 i x (output J l p 1 (L.P d i x)) := by
    fin_cases i
    · exact first (x := x) h one_pos (by simpa only [inv_one,one_smul] using! h.first hx 1 one_pos)
    · exact second (x := x) h one_pos (by simpa only [inv_one,one_smul] using! h.second hx 1 one_pos)
    exact normal (x := x) hh h one_pos
      (by simpa only [inv_one,one_smul] using! normal_rate hh h hx one_pos)
  rw [← hc hz,one_smul,pair_output]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Law
end
