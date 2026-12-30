module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Course
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform integer rounding of the clump grid at a small positive distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Shape

open Filter Readout Stage
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

variable {K n i m M N B a b : ℕ} {j k : Fin (K^2+1)} {v : Parameters}
    {x : Grid K n} {g y u c d : ℝ}

open Real (log exp)
open Trace (Poly close_to_zero log_large)
open Recovery.Layer.Band.Tree (extent width_extent)

def radius (d : ℝ) : ℕ := ⌊d^(-(1/30:ℝ))⌋₊

theorem floor_double {r : ℝ} (hr : 1 ≤ r) : r ≤ 2*(⌊r⌋₊:ℝ) := by
  have h : (1:ℝ) ≤ ⌊r⌋₊ := by
    exact_mod_cast (Nat.le_floor (by simpa using hr : ((1:ℕ):ℝ) ≤ r))
  linarith only [h,Nat.lt_floor_add_one r]

theorem poly_floor {m : ℝ → ℕ} (hm : Poly (fun d => (m d:ℝ))) (hc : 0 < c) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), m d ≤ ⌊d^(-c)⌋₊ := by
  filter_upwards [close_to_zero one_pos,hm.absorb hc] with d hd h
  apply Nat.le_floor
  rw [Real.rpow_neg hd.1.le,← one_div,le_div_iff₀ (Real.rpow_pos_of_pos hd.1 _)]
  exact h

theorem floor_ratio (hc : 0 < c) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 128 ≤ d^c*(⌊d^(-(2*c))⌋₊:ℝ) := by
  have hh : Poly (fun _ => (256:ℝ)) := Trace.Poly.const (by norm_num)
  filter_upwards [close_to_zero one_pos,hh.absorb hc] with d hd h
  have h₀ : 1 ≤ d^(-(2*c)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd.1 hd.2.le (by linarith only [hc])
  have h₁ : 256 ≤ d^(-c) := by
    rw [Real.rpow_neg hd.1.le,← one_div,le_div_iff₀ (Real.rpow_pos_of_pos hd.1 _)]
    exact h
  have h₂ := mul_le_mul_of_nonneg_left (floor_double h₀) (Real.rpow_nonneg hd.1.le c)
  rw [← Real.rpow_add hd.1,show c + -(2*c) = -c by ring] at h₂
  linarith only [h₁,h₂]

theorem grid (K n : ℕ) (hu : 0 < u) (hu' : u ≤ 1/100) {m : ℝ → ℕ}
    (hm : Poly (fun d => (m d:ℝ))) :
    ∃ c ∈ Set.Ioc (0:ℝ) (1/100), ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ x : Grid K n,
      m d+1 ≤ x.H ∧ 128 ≤ d^c*x.H ∧ x.H*x.span ≤ ⌊d^(-u)⌋₊ := by
  let Z := stop K n+1
  have hZ : (1:ℝ) ≤ (Z:ℝ) := by exact_mod_cast (Nat.succ_pos (stop K n))
  have hZ₀ := zero_lt_one.trans_le hZ
  let c := u/(2*Z)
  have hc : 0 < c := by unfold c; positivity
  have he : c*(2*Z) = u := div_mul_cancel₀ _ (by positivity)
  have hsmall : c ≤ 1/100 := by
    have hz := mul_le_mul_of_nonneg_left hZ hc.le
    linarith only [hz,hc,he,hu']
  have hp : Poly (fun d => ((4096+8*K+(m d+1):ℕ):ℝ)) := by
    push_cast
    exact (Trace.Poly.const (by positivity : 0 ≤ 4096+8*(K:ℝ))).add (hm.add (Trace.Poly.const zero_le_one))
  refine ⟨c,⟨hc,hsmall⟩,?_⟩
  filter_upwards [close_to_zero one_pos,floor_ratio hc,poly_floor hp (by positivity : 0 < 2*c)]
    with d hd hr hs
  let x : Grid K n := ⟨⌊d^(-(2*c))⌋₊,by omega,by omega⟩
  have hx : m d+1 ≤ x.H := by change m d+1 ≤ ⌊d^(-(2*c))⌋₊; omega
  refine ⟨x,hx,hr,Nat.le_floor ?_⟩
  rw [Grid.span,← pow_succ',Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.floor_le (Real.rpow_nonneg hd.1.le (-(2*c)))) Z).trans_eq ?_
  rw [← Real.rpow_mul_natCast hd.1.le,show -(2*c)*(Z:ℝ) = -u by linarith only [he]]

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
