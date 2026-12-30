module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stage.Final
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Ball
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Each stage fits in the large table and the last stage also fits in the thin annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Shape

open Filter Readout Stage
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

variable {K n i m M N B a b : ℕ} {j k : Fin (K^2+1)} {v : Parameters}
    {x : Grid K n}

def Grid.level (x : Grid K n) (g ζ : ℝ) (i : ℕ) : Level K :=
  ⟨x.bands i,x.wall i,2*g-ζ*i⟩

namespace Board

variable (h : Board x v m M N) {ζ : ℝ}

include h

theorem tiny (j : Fin (K^2+1)) :
    ((box (x.core j)).card:ℝ)*v.d^(3/8:ℝ) ≤ v.d^(1/3:ℝ) := by
  have h₀ : 2*(x.core j:ℝ)+1 ≤ v.d^(-v.g) := by
    refine le_trans ?_ h.short
    have := (x.inside 0 j).trans (x.bound 0 j)
    have := x.spare
    have := x.span_pos
    exact_mod_cast (by omega : 2*x.core j+1 ≤ x.H*x.span)
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
  push_cast
  have hh : 0 ≤ 2*(x.core j:ℝ)+1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) (x.core j)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh h₀ 3)
    (Real.rpow_nonneg v.rates.pos.le _)).trans ?_
  rw [← Real.rpow_mul_natCast v.rates.pos.le,← Real.rpow_add v.rates.pos]
  apply v.rates.weaker
  push_cast
  linarith only [v.rates.low]

theorem fits (hζ : 0 < ζ) (he : ζ*n = v.g) (hi : i ≤ n) :
    Fits v m (2*N) (8*N) x.small (x.level v.g ζ i) := by
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hζ.le
  have h₂ := mul_nonneg hζ.le (Nat.cast_nonneg (α := ℝ) i)
  have h₃ := h.small
  have h₄ := h.span
  have h₅ := h.outer
  refine ⟨?_,?_,x.gap i,?_,?_,h.margin i,h.tiny⟩
  · change 0 ≤ 2*v.g-ζ*i
    linarith only [h₁,he,v.rates.gain]
  · change 2*v.g-ζ*i ≤ 2*v.g
    exact sub_le_self _ h₂
  · change 2*N + m + x.span ≤ v.n
    omega
  change v.n + (x.span + m) ≤ 8*N
  omega

theorem advance (hζ : 0 < ζ) (hi : i < n) :
    Advance v M m (2*N) x.small ζ (x.level v.g ζ i) (x.level v.g ζ (i+1)) := by
  refine ⟨?_,?_,fun _ => rfl,x.widening hi,x.after hi,fun j =>
    ⟨_,h.leap (i+1) j,x.room hi j,x.covers h.localize (i+1) j,
      x.height_le (i+1) j,h.height (i+1) j⟩⟩
  · change 2*v.g-ζ*((i+1:ℕ):ℝ)+ζ ≤ 2*v.g-ζ*i
    push_cast
    linarith
  change 2*v.g-ζ*((i+1:ℕ):ℝ) ≤ 2*v.g-ζ*i
  push_cast
  linarith

theorem region (ζ : ℝ) (ha : a ≤ N) (hb : b ≤ N) (ht : x.H*x.span ≤ b) :
    Region v m (x.level v.g ζ n) a (a+2*b) (a+4*b) := by
  have hm := h.localize.trans (x.reserve.trans ht)
  have hs := (Nat.le_mul_of_pos_left _ x.pos).trans ht
  have h₁ := (x.strip n).trans ht
  have h₂ := h.outer
  refine ⟨?_,?_,by omega⟩
  · change a + m + 2 * (x.bands n).span * (2*K) + 2 * (x.bands n).span * (2*K) ≤ _
    omega
  change a + 2*b + (x.span+m) ≤ a + 4*b
  omega

end Board

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
