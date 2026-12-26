module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Single

/-! The relabeling preserves the scalar rates and the trivial charge.
Hence it preserves the entire sector summand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

open XY.Current (monomial direction sector)
open Five.Angular (rate atom)

theorem single_strength (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ) (a : Bond E 1) :
    Leaf.strength α s T (single E a) =
      strength (fun i => α i*T i) (fun b => T b.1/s) a := by
  cases a <;> rfl

theorem single_bias (t : E → ℝ) (a : Bond E 1) :
    Leaf.bias t (single E a) = bias t a := by
  rcases a with ⟨_, _ | _⟩ | _ <;> rfl

theorem single_rate (α : Side E → ℝ) (t : E → ℝ) (s : ℝ) (T : Side E → ℝ) (a : Bond E 1)
    (b : Bool) :
    rate (Leaf.strength α s T) (Leaf.bias t) (single E a,b) =
      rate (strength (fun i => α i*T i) (fun b => T b.1/s)) (bias t) (a,b) := by
  simp only [rate, Five.Angular.bias, single_strength, single_bias]

variable [Fintype E]

theorem single_charge (u v : E → V) (n : Flow (Bond E 1)) (x : Vertex V E 1 → Circle) :
    monomial (direction (χ u v)) n x =
      Merge.charge (Leaf.src u v) (Leaf.dst V) (Arrow.net (relabel E n)) (leafAngle x) := by
  rw [net_apply, charge_apply, ← (single E).prod_comp]
  exact prod_congr rfl fun a _ => by rw [single_apply, net_relabel]

theorem single_conservation (u v : E → V) (n : Flow (Bond E 1)) :
    monomial (direction (χ u v)) n = 1 ↔
      Merge.charge (Leaf.src u v) (Leaf.dst V) (Arrow.net (relabel E n)) = 1 := by
  constructor
  · intro h
    ext x : 1
    have he := single_charge u v n (angleDiff x)
    rw [h, leafAngle_diff] at he
    exact he.symm
  · intro h
    ext x : 1
    rw [single_charge, h]
    rfl

theorem single_sector (u v : E → V) (α : Side E → ℝ) (t : E → ℝ) (s : ℝ) (T : Side E → ℝ)
    (n : Flow (Bond E 1)) :
    sector (direction (χ u v))
      (rate (strength (fun i => α i*T i) (fun b => T b.1/s)) (bias t)) 1 n =
      atom (Leaf.src u v) (Leaf.dst V) (Leaf.strength α s T) (Leaf.bias t) (relabel E n) := by
  rw [sector, one_mul, atom, sector, one_mul, Merge.character_net]
  refine if_congr (single_conservation u v n) ?_ rfl
  rw [XY.Current.weight, XY.Current.weight]
  conv_rhs => rw [Fintype.prod_prod_type, ← (single E).prod_comp]
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun a _ => prod_congr rfl fun b _ => by rw [single_rate, relabel_apply]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
