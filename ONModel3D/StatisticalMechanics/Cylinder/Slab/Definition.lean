module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Bridge
import Mathlib.Tactic

/-! Two batches on opposite halves of the periodic cylinder. The second
batch is read backward, with the same differences as the first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

open Band

def double (i : Fin N) (k d a : ℕ) (σ : Periodic.T L.val L → Spin N) :=
  batch i k d a (fun j => Periodic.slice (j.val : ZMod L.val) σ) *
  batch i k d a (fun j =>
    Periodic.slice ((↑(L.val / 2 + 2*k) - j.val) : ZMod L.val) σ)

theorem continuous_double (L : ℕ+) (i : Fin N) (k d a : ℕ) :
    Continuous (double (L := L) i k d a) :=
  ((continuous_batch L i k d a).comp
    (continuous_pi fun _ => Periodic.continuous_slice _ _ _)).mul
    ((continuous_batch L i k d a).comp
      (continuous_pi fun _ => Periodic.continuous_slice _ _ _))

abbrev Path (N L : ℕ+) (m : ℕ) := Fin (m+1) → Layer N L

abbrev base (N L : ℕ+) (β : ℝ) (m : ℕ) :=
  Measure.pi fun _ : Fin (m+1) => law N L β

def join (β : ℝ) (u : ℕ) (s t : Path N L m) :=
  P N L β u (s 0) (t 0) * P N L β u (s (Fin.last m)) (t (Fin.last m))

theorem continuous_join (N L : ℕ+) (β : ℝ) (m u : ℕ) :
    Continuous (fun z : Path N L m × Path N L m => join β u z.1 z.2) := by
  have h (i : Fin (m+1)) : Continuous fun z : Path N L m × Path N L m =>
      P N L β u (z.1 i) (z.2 i) := by
    have hc : Continuous (fun z : Path N L m × Path N L m => (z.1 i,z.2 i)) := by fun_prop
    exact (continuous_P N L β u).comp hc
  exact (h _).mul (h _)

def link (N L : ℕ+) (β : ℝ) (m u : ℕ) : C(Path N L m × Path N L m, ℂ) :=
  ⟨fun z => ↑(join β u z.1 z.2), Complex.continuous_ofReal.comp (continuous_join _ _ _ _ _)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
