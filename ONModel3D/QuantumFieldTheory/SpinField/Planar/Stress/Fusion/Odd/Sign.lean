module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Assign.Basic

/-!
# Exposing two positive legs in the folded assignment sum

The same field weight multiplies all assignments of the interior
legs. Replica exchange identifies the two same-sheet sums, and
positivity bounds each by the mixed-sheet sum.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Replica hiding price
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open scoped Topology
open Replica.Probe (assign)
open Scaling.Collision.Odd.Positive (pair)
open Replica.Free (physical swap)
open Scaling.Collision.Ring (scaled spinUnit_pos)

def block (F : Legs → Legs → ℝ) (A B : List Site) (p q : Site) (a b : Bool) : ℝ :=
  ∑ σ, ∑ τ, F ((a,p)::(b,q)::assign A σ) (assign B τ)

private theorem double_sum (A B P N : List Site) (G : Legs → Legs → ℝ) :
    (∑ σ, ∑ τ, G (assign (A ++ P) σ) (assign (B ++ N) τ)) =
      ∑ s, ∑ t, ∑ σ, ∑ τ, G (assign A s ++ assign P σ) (assign B t ++ assign N τ) := by
  rw [Terminal.sum_assign_append A P (fun X => ∑ τ, G X (assign (B ++ N) τ))]
  exact Finset.sum_congr rfl fun s _ => by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin B.length → Bool)))]
    exact Finset.sum_congr rfl fun σ _ =>
      Terminal.sum_assign_append B N (G (assign A s ++ assign P σ))

variable (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (Γ : Gauge) (L : ℝ)
    (P N A B : List Site) (p q : Site)

private def multiplier :=
  spinUnit z n ^ (A.length + P.length + 1 + 1 + (B.length + N.length)) /
    Layer.vacuum ν (S.field z n) Finset.univ / 2 ^ (P.length + N.length) /
      normalAt Γ L N.length

private theorem block_pair (a b : Bool) :
    multiplier S ν z n Γ L P N A B *
      pair ν (Layer.total (S.field z n) Finset.univ) (A ++ P) (B ++ N) p q a b =
    block (foldedAt S ν z n Γ L P N) A B p q a b := by
  rw [Scaling.Collision.Odd.Positive.pair, double_sum A B P N (fun U V =>
    physical ν (Layer.total (S.field z n) Finset.univ) ((a,p)::(b,q)::U) V), block,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [multiplier, foldedAt, avg, Stack.read, scaled, Layer.read, List.cons_append,
    List.length_cons, List.length_append, Probe.assign_length,
    ← Finset.sum_div, ← Finset.mul_sum]
  ring

private theorem block_swap (a b : Bool) :
    block (foldedAt S ν z n Γ L P N) A B p q (!a) (!b) =
      block (foldedAt S ν z n Γ L P N) A B p q a b := by
  let F := foldedAt S ν z n Γ L P N
  let G (X Y : Legs) := F ((a,p)::(b,q)::X) Y
  have hswap := avg_swap A B (fun X Y => F ((!a,p)::(!b,q)::X) Y)
  have hh (X Y : Legs) : F ((!a,p)::(!b,q)::swap X) (swap Y) = G X Y :=
    folded_swap_at S ν z n Γ L P N ((a,p)::(b,q)::X) Y
  simp only [avg, hh] at hswap
  exact (div_left_inj₀ (by positivity : (2:ℝ) ^ (A.length + B.length) ≠ 0)).mp hswap.symm

theorem block_bound {ν : State} (hν : IsFreeBoundaryState betaChi ν) {L : ℝ} (hL : 0 < L) :
    |block (foldedAt S ν z n Γ L P N) A B p q true true| ≤
      block (foldedAt S ν z n Γ L P N) A B p q true false := by
  have hm : 0 < multiplier S ν z n Γ L P N A B :=
    div_pos (div_pos (div_pos (pow_pos (spinUnit_pos z n) _)
      (Layer.vacuum_pos ν _ _)) (pow_pos zero_lt_two _)) (pow_pos (Γ.pos hL) _)
  have ht := mul_le_mul_of_nonneg_left (Scaling.Collision.Odd.Positive.bound hν
    (Layer.total (S.field z n) Finset.univ) (A ++ P) (B ++ N) p q) hm.le
  rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm,mul_add,mul_add,
    block_pair,block_pair,block_pair,block_pair,
    show block (foldedAt S ν z n Γ L P N) A B p q false false = _ from
      block_swap S ν z n Γ L P N A B p q true true,
    show block (foldedAt S ν z n Γ L P N) A B p q false true = _ from
      block_swap S ν z n Γ L P N A B p q true false,
    ← two_mul, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  exact (mul_le_mul_iff_right₀ zero_lt_two).mp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
