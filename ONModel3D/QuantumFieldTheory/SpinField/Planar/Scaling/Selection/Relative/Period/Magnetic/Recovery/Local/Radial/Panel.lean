module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Constructor
import Mathlib.Tactic.Ring

/-! A finite radial panel is specified by readings on single
diagrams. An arbitrary row is applied only after the full jet has
been taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open UniqueCFT.Rigidity.Arc (Jet)
open Power (diagonal shift pure)
open Module Finset
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ}


open Network
variable {Ω : Type} [MeasurableSpace Ω]


open Network.Flow
variable {ι κ V O : Type} [Fintype ι] [Fintype κ] [AddCommGroup V] [Module (Jet ℂ n) V]
    {e : Basis ι ℝ (κ → (Jet ℂ n))} {a : Mark.Chain κ (Jet ℂ n) V} {q : (Jet ℂ n)} {w : Ω → ℝ}
    {arm sh : ℕ → N Ω →L[ℝ] N Ω}


structure Panel (O : Type) (e : Basis ι ℝ (κ → (Jet ℂ n))) (a : Mark.Chain κ (Jet ℂ n) V)
    (q : (Jet ℂ n)) (w : Ω → ℝ) (arm sh : ℕ → N Ω →L[ℝ] N Ω) where
  state : Ω → V
  table : O → Values n (Table.Map Ω)
  view : O → V →ₗ[(Jet ℂ n)] (Jet ℂ n)
  column : ι → (Values n (N Ω))
  detectors : κ → Values n (Table.Map Ω)
  weight : ∀ z, w z ≠ 0
  pull_arm : ∀ j f, ∃ g, ∀ x, N.eval _ (arm j x) f = N.eval _ x g
  pull_shrink : ∀ j f, ∃ g, ∀ x, N.eval _ (sh j x) f = N.eval _ x g
  fast : Radial.fast (fun k => graded q (k+1) (arm k))
  null : ∀ x : (Values n (N Ω)), (∀ o, Local.read x (table o) = 0) →
    ∀ i, Local.read x (detectors i) = 0
  raw : ∀ o z k,
    Local.read (graded q k (sh k) (atom w (1,z))) (table o) =
      a.read (view o) (state z) k
  mark : ∀ o z k,
    Local.read (graded q (k+1) (arm k) (atom w (1,z))) (table o) =
      view o (a.marked k (state z))
  high : ∀ z k i,
    Local.read (graded q (k+1) (sh (k+1)) (atom w (1,z))) (detectors i) =
      a.row (state z) (k+1) i
  low : ∀ o k i,
    Local.read (graded q (k+1) (arm k) (column i)) (table o) =
      a.edge (view o) k (e i)

theorem graded_atom (P : Values n (Table.Map Ω)) (q b : (Jet ℂ n)) (j : ℕ)
    (U : N Ω →L[ℝ] N Ω) (z : Ω) :
    Local.read (graded q j U (atom w (b,z))) P =
      b * Local.read (graded q j U (atom w (1,z))) P := by
  let f := fun i => (N.eval Ω).flip (P i)
  change pair f (graded q j U (atom w (b,z))) =
    b * pair f (graded q j U (atom w (1,z)))
  rw [atom,atom,graded_pure,graded_pure,pair_pure,pair_pure,mul_one,mul_left_comm]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
