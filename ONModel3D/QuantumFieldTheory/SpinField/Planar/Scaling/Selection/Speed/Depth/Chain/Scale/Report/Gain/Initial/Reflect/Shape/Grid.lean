module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stage.Definition
import Mathlib.Tactic.Linarith

/-! A grid of integer powers with room for every clump band and stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Shape

open Filter Readout Stage
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

variable {K n i m M N B a b : ℕ} {j k : Fin (K^2+1)} {v : Parameters}

/-- Powers of H are shared by all stages. The largest power leaves one
more factor H available for all boundary and counting constants. -/
structure Grid (K n : ℕ) where
  H : ℕ
  large : 4096 ≤ H
  count : 8*K ≤ H

def start (n j : ℕ) := (2*n+3)*j+4

def stop (K n : ℕ) := start n (K^2+1)

theorem before {u w : ℕ} (h : u < w) : start n u + 2*n + 2 < start n w := by
  have hh := Nat.mul_le_mul_left (2*n+3) (show u+1 ≤ w from h)
  rw [Nat.mul_succ] at hh
  unfold start
  omega

namespace Grid

variable (x : Grid K n)

def small := x.H^2

def span := x.H^(stop K n)

def core (j : Fin (K^2+1)) := x.H^(start n j.val)

def edge (i : ℕ) (j : Fin (K^2+1)) := x.H^(start n j.val + 2*min i n + 1)

def wall (i : ℕ) (j : Fin (K^2+1)) := x.H*x.edge i j

def height (i : ℕ) (j : Fin (K^2+1)) := 128*x.edge i j

theorem pos : 0 < x.H := lt_of_lt_of_le (by decide) x.large

theorem grow (h : a ≤ b) : x.H^a ≤ x.H^b := Nat.pow_le_pow_right x.pos h

theorem jump (h : a < b) : 4096*x.H^a ≤ x.H^b := by
  refine (Nat.mul_le_mul_right _ x.large).trans ?_
  rw [← pow_succ']
  exact x.grow h

theorem high : x.H ≤ x.small := by
  rw [small]
  exact le_self_pow₀ x.pos (by decide)

theorem tiny (j : Fin (K^2+1)) : 4096*x.small ≤ x.core j :=
  x.jump (by unfold start; omega)

theorem base (j : Fin (K^2+1)) : x.small ≤ x.core j := by
  have := x.tiny j
  omega

theorem inside (i : ℕ) (j : Fin (K^2+1)) : x.core j ≤ x.edge i j :=
  x.grow (by omega)

theorem top (i : ℕ) (j : Fin (K^2+1)) : x.wall i j ≤ x.span := by
  unfold wall edge span stop
  rw [← pow_succ']
  have := before (n := n) j.isLt
  exact x.grow (by omega)

theorem big (i : ℕ) (j : Fin (K^2+1)) : 4096*x.edge i j ≤ x.wall i j :=
  Nat.mul_le_mul_right _ x.large

theorem bound (i : ℕ) (j : Fin (K^2+1)) : x.edge i j ≤ x.span := by
  have := (x.big i j).trans (x.top i j)
  omega

theorem span_pos : 0 < x.span := pow_pos x.pos _

theorem reserve : x.H ≤ x.H*x.span := Nat.le_mul_of_pos_right _ x.span_pos

theorem spare : 4096*x.span ≤ x.H*x.span := Nat.mul_le_mul_right _ x.large

theorem step (hi : i < n) (j : Fin (K^2+1)) : 4096*x.wall i j ≤ x.edge (i+1) j := by
  unfold wall edge
  rw [← pow_succ',min_eq_left hi.le,min_eq_left (show i+1 ≤ n from hi)]
  exact x.jump (by omega)

theorem ordered (i : ℕ) (h : j < k) : 100*(x.edge i j:ℝ) < x.core k := by
  have h₁ := before (n := n) (show j.val < k.val from h)
  have h₂ := x.jump (by omega : start n j.val + 2*min i n + 1 < start n k.val)
  have h₃ : 0 < x.H^(start n j.val + 2*min i n + 1) := pow_pos x.pos _
  unfold edge core
  exact_mod_cast (by omega : 100*x.H^(start n j.val + 2*min i n + 1) < x.H^(start n k.val))

end Grid

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
