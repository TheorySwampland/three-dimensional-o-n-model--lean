module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial.Replica
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.WordInsertion

/-! Exact lattice positions and convergence of moving observations,
including the two fixed outer legs, on the physical sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

open Critical Heat Quadrature Filter Set
open QFTInfra.Foundation (Point)
open Stress (position)
open scoped Topology

variable {m : ℕ} {K : Fin m → Set (Point 2)}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t : ℝ} {P Q : FieldLaw 2} {I : Type} {l : Filter I} {k : I → ℕ}

def mesh (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (n : ℕ) : Spacing :=
  reciprocal (u n) (h.pos n)

def tiles (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (hK : ∀ i, IsCompact (K i))
    (n : ℕ) : Grid K := tile hK (mesh h n)

theorem gridCharge (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hK : ∀ i, IsCompact (K i)) (r : Fin m → Bool) (n : ℕ) (x : Position m) :
    Quadrature.charge (tiles h hK) r n x = Sign.charge r (Collision.cell (mesh h n) ∘ x) := by
  rw [Quadrature.charge,tiles,index]

theorem moving (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hk : Tendsto k l atTop) {x : I → Point 2} {y : Point 2} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => position (mesh h (k i)) (Collision.cell (mesh h (k i)) (x i)))
      l (𝓝 y) := by
  have ha : Tendsto (fun i => (mesh h (k i)).val) l (𝓝 0) :=
    (show Vanishing (mesh h) from vanishing_reciprocal h.strict h.pos).comp hk
  have hl : Tendsto (fun i => (mesh h (k i)).val + dist (x i) y) l (𝓝 0) := by
    simpa only [add_zero] using ha.add (tendsto_iff_dist_tendsto_zero.mp hx)
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ hl)
  exact fun i => (dist_triangle _ (x i) y).trans (add_le_add (Collision.rounded_dist _ _) le_rfl)

theorem placement (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hk : Tendsto k l atTop) {x : I → Position m} {y : Position m} (hx : Tendsto x l (𝓝 y))
    (d : Kernel.Position) :
    Tendsto (fun i => position (mesh h (k i)) ∘ Collision.cell (mesh h (k i)) ∘ attach d (x i))
      l (𝓝 (attach d y)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply moving h hk
  cases j using Fin.cases with
  | zero => exact tendsto_const_nhds
  | succ j =>
    cases j using Fin.cases with
    | zero => exact tendsto_const_nhds
    | succ j =>
      simpa only [attach,Fin.cons_succ] using tendsto_pi_nhds.mp hx j

theorem tail (a : Spacing) (d : Kernel.Position) (x : Position m) :
    Sign.tail (Collision.cell a ∘ attach d x) = Collision.cell a ∘ x := by
  funext i
  simp only [Sign.tail,Function.comp_apply,attach,Fin.cons_succ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial
