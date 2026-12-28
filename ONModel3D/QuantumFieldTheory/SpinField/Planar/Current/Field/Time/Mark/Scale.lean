module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Environment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Order
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.State

/-! Initial radii for a physical site-to-field path. In a fresh block
the same factor, the square root of the terminal radius, multiplies the
mass and the first time moment. The background without the field agrees
with the original weakened graph for every lattice test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open NonGaussian Bridge StatisticalMechanics.Susceptibility.Average Trail
open Chain.Signed (environment)
open Relative.Weak (State)
open Scaling.Thermal.Length.Source (table table_nonneg)

variable {V E : Type} (R : Rotor V E) {q : V → ℝ} {u : ℝ}

def scaled (q : V → ℝ) (u : ℝ) : Rotor V E := { R.weaken q with
  f x := R.f x * Real.sqrt (q x) * Real.sqrt u
  field x := mul_nonneg ((R.weaken q).field x) (Real.sqrt_nonneg _) }

theorem scaled_graph (q : V → ℝ) (u : ℝ) :
    environment R.graph (table q u) = (scaled R q u).graph := by
  have he : R.graph.weaken (table q u) = (scaled R q u).rate := by
    funext e
    cases e <;> rfl
  unfold environment Rotor.graph
  congr 1

variable [Fintype V] [Fintype E]

theorem scaled_state (q : V → ℝ) (u : ℝ) (P : Site → V) :
    State.ofGraph (scaled R q u).base 1 P = State.ofGraph R.base q P := by
  unfold State.ofGraph
  congr 1
  funext p
  rw [Graph.weaken_one]
  rfl

theorem partition_one : Exchange.partition R.base R.field 1 = partition R := by
  ext r
  rw [Exchange.partition_apply,partition_apply]
  rfl

variable [DecidableEq V]

theorem point_full (x i : V) :
    Weak.point R.graph 1 (some x) none (some i) = fromSite R x (time i) := by
  have h := Exchange.point_eq R.base R.field zero_lt_one le_rfl full x i
  have ht : table (1 : V → ℝ) 1 = 1 := by funext z; cases z <;> rfl
  rw [partition_one,mul_one,partition_apply] at h
  change Weak.point R.graph (table 1 1) (some x) none (some i) = _ at h
  rw [ht] at h
  rw [fromSite_first]
  exact h

theorem scaled_mass (hq : 0 ≤ q) (hu : 0 ≤ u) (x : V) (hx : q x = 1) :
    Bridge.response R.graph (table q u) (some x) none =
      Real.sqrt u * (scaled R q u).moment x 1 := by
  rw [environment_response R.graph (table_nonneg hq hu),scaled_graph,Ghost.field]
  change Real.sqrt (q x) * Real.sqrt u * _ = _
  rw [hx,Real.sqrt_one,one_mul]

theorem scaled_point (hq : 0 ≤ q) (hq' : q ≤ 1) (hu : 0 < u) (hu' : u ≤ 1)
    (x i : V) (hx : q x = 1) (hi : q i = 1) :
    Weak.point R.graph (table q u) (some x) none (some i) =
      Real.sqrt u * fromSite (scaled R q u) x (time i) := by
  have he : table q u ≤ 1 := by
    rintro (_|j)
    · exact hu'
    exact hq' j
  rw [environment_point R.graph (table_nonneg hq hu.le) he _ none _ hu,scaled_graph,point_full]
  change Real.sqrt (q x) * Real.sqrt u * q i * _ = _
  rw [hx,hi,Real.sqrt_one,one_mul,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
end
