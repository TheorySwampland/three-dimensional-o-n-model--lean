module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Frozen
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Lattice
import Mathlib.Tactic.Ring

/-! Finite-spacing bookkeeping for one diagonal shear observable.
The common contact term can be removed before taking any limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical MeasureTheory ConformalFieldTheory FirstZero.Ball
open Selection.Observation (variance rate variance_law variation_pair)
open UniqueCFT (timeWardVariation)

variable {S : LatticeFamily} {p : RealTest} {a : Spacing}
    {n : ℕ} {l : Fin n → Fin 2} {f u v : Fin n → RealTest}

private theorem insert_add (ν : Collision.State) (hS : IsRawField S)
    (z : Spacing → Spacing) (a : Spacing) (l : Fin n → Fin 2) (f u v : Fin n → RealTest) :
    Lattice.insert (law ν S z a) l f (u + v) = Lattice.insert (law ν S z a) l f u +
      Lattice.insert (law ν S z a) l f v := by
  simp only [Lattice.insert, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi (w : Fin n → RealTest) := (lattice_scaled hS z).integrable_product ν a
    (fun j => componentTest (l j) (Function.update f i (w i) j))
  unfold RealWord mixedMoment
  refine Eq.trans ?_ (integral_add (hi u) (hi v))
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Lattice.product_replace]
  simp only [Pi.add_apply, componentTest, map_add, mul_add]

structure Word where
  move : Motion
  n : ℕ
  label : Fin n → Fin 2
  test : Fin n → RealTest

namespace Word

def probe (p : RealTest) : Word := ⟨.dilation, 2, fun _ => 0, fun _ => p⟩

def time (l : Fin n → Fin 2) (f : Fin n → RealTest) : Word :=
  ⟨.special, n, l, f⟩

def contact (w : Word) (μ : FieldLaw 2) : ℝ :=
  Lattice.insert μ w.label w.test (w.move.mark ∘ w.test)

/-- Solenoidal Ward error for a diagonal reading of the traceless tensor. -/
def drift (w : Word) (μ : FieldLaw 2) (b : ℝ) : ℝ :=
  Lattice.insert μ w.label w.test (w.move.slide ∘ w.test) + 3 * b

/-- The scalar primitive tested against the divergence divided by three. -/
def scalar (w : Word) (μ : FieldLaw 2) (b : ℝ) : ℝ :=
  Lattice.insert μ w.label w.test (w.move.stretch ∘ w.test) - 3 * b

/-- Remove the common contact for the current cutoff. -/
def remainder (w : Word) (μ : FieldLaw 2) (b k : ℝ) : ℝ :=
  w.scalar μ b - k * w.contact μ

theorem decomposition (ν : Collision.State) (hS : IsRawField S)
    (z : Spacing → Spacing) (a : Spacing) (w : Word) (b k : ℝ) :
    let μ := law ν S z a
    w.drift μ b + w.remainder μ b k =
      Lattice.insert μ w.label w.test (w.move.transport ∘ w.test) - k * w.contact μ := by
  have he : w.move.transport ∘ w.test =
      w.move.slide ∘ w.test + w.move.stretch ∘ w.test := by
    funext i
    simp only [Pi.add_apply, Function.comp_apply, Motion.slide, sub_add_cancel]
  dsimp only
  rw [drift, remainder, scalar, he, insert_add ν hS z a]
  ring

theorem probe_contact (μ : FieldLaw 2) (p : RealTest) :
    (probe p).contact μ = 2 * variance μ p := by
  change (∑ i : Fin 2, RealWord μ (fun _ => 0) (Function.update (fun _ => p) i p)) = _
  simp [variance]

theorem unit_contact (ν : Collision.State) (hS : IsRawField S)
    (ha : 0 < probeNorm ν S p a) :
    (probe p).contact (law ν S (probeUnit ν S p) a) = 2 := by
  rw [probe_contact, variance_law ν hS]
  simp [probeUnit, ha, ha.ne']

theorem measured (ν : Collision.State) (hS : IsRawField S)
    (ha : 0 < probeNorm ν S p a)
    (hu : ∀ i x, u i x = timeWardVariation 0 (f i) x)
    (hv : ∀ i x, v i x = timeWardVariation 1 (f i) x)
    (l : Fin n → Fin 2) (b c k : ℝ) :
    let μ := law ν S (probeUnit ν S p) a
    let w := time l f
    Lattice.residual μ p l f u v =
      w.drift μ b + w.remainder μ b k -
        w.contact μ / 2 * ((probe p).drift μ c + (probe p).remainder μ c k) := by
  have he : u = Motion.special.transport ∘ f := by
    funext i
    apply SchwartzMap.ext
    intro x
    simp only [hu, Motion.special_apply, zero_mul, add_zero, Function.comp_apply]
  have hd : v = u + Motion.special.mark ∘ f := by
    funext i
    apply SchwartzMap.ext
    intro x
    simp only [hv, Motion.special_apply, one_mul, he, Pi.add_apply, add_apply,
      Function.comp_apply]
  let μ := law ν S (probeUnit ν S p) a
  have hp : Lattice.insert μ (probe p).label (probe p).test
      ((probe p).move.transport ∘ (probe p).test) = 2 * rate μ p := variation_pair μ p
  dsimp only
  rw [decomposition ν hS, decomposition ν hS, unit_contact ν hS ha, hp,
    Lattice.residual, hd, insert_add ν hS, he]
  simp only [contact, time]
  ring

end Word

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
