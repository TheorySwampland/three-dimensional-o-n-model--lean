module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Shape.Jump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Constants fixed before the spatial exponents and the prescribed order of the exceptional mass. -/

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
open NonGaussian MeasureTheory Stress.Fixed

local notation "Ω" => SpinConfiguration 2

structure Physics where
  ν : ProbabilityMeasure Ω
  b : ℝ
  W : ℝ
  κ : ℝ
  H : ℝ
  free : IsFreeBoundaryState betaChi ν
  dim : 3 < b
  upper : b ≤ 4
  wall : 0 < W
  floor : 0 < κ
  unit : κ ≤ 1
  cuts : Wall.Cuts ν H

namespace Physics

variable (P : Physics)

def gain := (P.b-3)/500000

def cost := max 10000 (max (2*(P.κ⁻¹)^27) ((P.W+1)*P.H^3))

theorem pos : 0 < P.gain := div_pos (sub_pos.mpr P.dim) (by norm_num)

theorem low : P.gain ≤ 1/1000 := by
  unfold gain
  linarith only [P.upper]

theorem large : 10000 ≤ P.cost := le_max_left _ _

theorem nonneg : 0 ≤ P.cost := (by norm_num : (0:ℝ) ≤ 10000).trans P.large

end Physics

def allowance (B : ℕ) := 100*(B:ℝ)

def extra (K B : ℕ) := max (2*allowance B+5) ((K:ℝ)+1)

def cutoff (B : ℕ) (d : ℝ) := -(log d * allowance B)

theorem allowance_large (hB : 1 ≤ B) : 6 ≤ allowance B := by
  unfold allowance
  linarith only [(Nat.one_le_cast.mpr hB : (1:ℝ) ≤ B)]

theorem extra_pos (K B : ℕ) : 0 < extra K B :=
  lt_of_lt_of_le (by positivity : 0 < (K:ℝ)+1) (le_max_right _ _)

theorem cutoff_nonneg (hd : 0 < d) (hd' : d ≤ 1) : 0 ≤ cutoff B d :=
  neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hd.le hd')
    (by unfold allowance; positivity))

theorem cutoff_exp (B : ℕ) (hd : 0 < d) : exp (-cutoff B d) = d^(allowance B) := by
  rw [cutoff,neg_neg,Real.rpow_def_of_pos hd]

theorem cutoff_inv (B : ℕ) (hd : 0 < d) : exp (cutoff B d) = d^(-allowance B) := by
  rw [cutoff,Real.rpow_def_of_pos hd,mul_neg]

/-- The choice of the number of iterations, grid exponent and threshold drop. -/
structure Request (P : Physics) (B : ℕ) (y u ε : ℝ) where
  K : ℕ
  n : ℕ
  c : ℝ
  ζ : ℝ
  order : 1 ≤ B
  small : y ≤ P.gain
  thin : 0 < u
  inner : u ≤ y
  slack : 0 < ε
  narrow : c ∈ Set.Ioc (0:ℝ) (1/100)
  count : allowance B+1 ≤ (K:ℝ)/20
  long : 10*(B:ℝ) ≤ P.gain*n
  drop : 0 < ζ
  bound : ζ ≤ P.gain
  reaches : ζ*n = P.gain

theorem request (P : Physics) {ε : ℝ} (hB : 1 ≤ B) (hy : y ≤ P.gain) (hu : 0 < u)
    (hu' : u ≤ y) (hε : 0 < ε) {m : ℝ → ℕ} (hm : Poly (fun d => (m d:ℝ))) :
    ∃ s : Request P B y u ε, ∀ᶠ d in 𝓝[>] (0:ℝ),
      ∃ x : Grid s.K s.n, Ground x P.gain y u s.c d (m d) := by
  obtain ⟨K,n,ζ,hK,hn,hζ,hζ',he⟩ := counts B P.pos
  obtain ⟨c,hc,hh⟩ := ground K n P.low hy hu hu' hm
  exact ⟨⟨K,n,c,ζ,hB,hy,hu,hu',hε,hc,hK,hn,hζ,hζ',he⟩,hh⟩

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
