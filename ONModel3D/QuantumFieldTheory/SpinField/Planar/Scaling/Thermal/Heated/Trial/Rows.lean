module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial.Layer

/-! The coarse estimate may be taken on the actual signed lattice
placements. There is no grid enumeration, limiting observable or
choice of a maximizing magnetic word in that estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

open Critical Heat Quadrature Filter Set
open QFTInfra.Foundation (Point)
open Diagonal (Positions)
open scoped Topology

variable {m : ℕ} {K : Fin m → Set (Point 2)} {d : Kernel.Position}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t : ℝ} {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {D : Marking ν t u} {E : SingleBond}

def raw (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (d : Kernel.Position) (v : Point 2) (j : Fin 3) (r : Fin m → Bool)
    (n : ℕ) (x : Position m) : Layer :=
  let a := mesh h n
  let b := Quadrature.row ν t (u n)
  let e := Layer.edge (Collision.cell a v,j)
  Layer.lattice b (outerWord a d) e (b e) (Unit.p ν (u n))⁻¹
    (Layer.multiplier h n ^ m) (Sign.charge r (Collision.cell a ∘ x))

def quadratic (F : (Fin (m+m) → Bool) → Position (m+m) → Layer)
    (r : Fin m → Bool) (w : Fin m → Point 2 → ℝ) (z : Positions (Fin m)) : ℝ :=
  Layer.mixed (Quadrature.weight w z)
    (F (Fin.append r (reverse r)) (both z)) (F (Fin.append r r) (both z))

def rows (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (d : Kernel.Position)
    (v : Point 2) (j : Fin 3) (r : Fin m → Bool) (w : Fin m → Point 2 → ℝ)
    (n : ℕ) : Positions (Fin m) → ℝ :=
  quadratic (fun l => raw h d v j l n) r w

theorem rows_eq (hw : ∀ n, D.word n = outerWord (mesh h n) d)
    (hK : ∀ i, IsCompact (K i)) (j : Fin 3) (r : Fin m → Bool) (w : Fin m → Point 2 → ℝ) :
    replica D j (tiles h hK) r (normalized (Layer.multiplier h) w) = rows h d D.z j r w := by
  funext n z
  simp only [replica_eq,differenceLayer,sumLayer,gridCharge,Quadrature.layer,hw,
    rows,quadratic,raw,doubled,inverted,div_eq_mul_inv,two_mul]
  rfl

theorem rows_limit (hw : ∀ n, D.word n = outerWord (mesh h n) d)
    (hf : Frame K d D.z) (j : Fin 3) (r : Fin m → Bool) (w : Fin m → Point 2 → ℝ)
    (z : Positions (Fin m)) (a : Quadrature.weight w z ≠ 0 →
      Layer.Limit (fun n =>
        differenceLayer D j (tiles h hf.compact) r (Layer.multiplier h) n z) atTop
          (sample E P d D.z (Fin.append r (reverse r)) (both z)) ∧
      Layer.Limit (fun n =>
        sumLayer D j (tiles h hf.compact) r (Layer.multiplier h) n z) atTop
          (sample E P d D.z (Fin.append r r) (both z))) :
    Tendsto (fun n => rows h d D.z j r w n z) atTop
      (𝓝 (quadratic (sample E P d D.z) r w z)) := by
  by_cases hz : Quadrature.weight w z = 0
  · simp only [rows,quadratic,Layer.mixed,hz,zero_mul]
    exact tendsto_const_nhds
  rw [← rows_eq hw hf.compact]
  simp only [replica_eq,quadratic]
  exact (a hz).1.mixed (a hz).2 _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial
