module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Global
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Average

/-! A test entirely in terms of original spin readings. The sensor
and the contact may be regularized, but one sequence of reflected
spin observables is used for every cutoff and every magnetic word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical NonGaussian Collision ConformalFieldTheory Filter QFTInfra.Foundation
open scoped Topology

structure Experiment (ν : State) where
  sensor : ℕ → ℕ → Sensor
  contact : ℕ → ℕ → ℝ
  mirror : ℕ → Mirror ν

namespace Experiment

variable {ν : State} (e : Experiment ν) (S : LatticeFamily) (p : RealTest)

/-- No spectral data are chosen as inputs to the trial. -/
def trial (hν : IsFreeBoundaryState betaChi ν) : Trial :=
  ⟨e.sensor, e.contact, Mirror.band e.mirror hν⟩

def shear (w : Word) (s j : ℕ) : ℝ :=
  Lattice.insert (sample ν S p j) w.label w.test (w.move.slide ∘ w.test) -
    (e.sensor s j).pairing ν S (probeUnit ν S p) (mesh j) w

def axial (w : Word) (s j : ℕ) : ℝ :=
  w.remainder (sample ν S p j)
    ((e.sensor s j).diagonal ν S (probeUnit ν S p) (mesh j) w) (e.contact s j)

def Checks (w : Word) : Prop :=
  Tendsto (Function.uncurry (e.shear S p w)) (atTop.curry atTop) (𝓝 0) ∧
    Mirror.Reads e.mirror (e.axial S p w)

def Covers : Prop :=
  e.Checks S p (Word.probe p) ∧
    ∀ n : ℕ, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2,
      ∃ (x : Config 2 n) (U : Set (Config 2 n)),
        Function.Injective x ∧ U ∈ 𝓝 x ∧
        ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) →
          FirstZero.Ball.Separate f →
          (∀ y : Config 2 n, (∀ i, y i ∈ tsupport ⇑(f i)) → y ∈ U) →
          e.Checks S p (Word.time l f)

variable {S p e} {w : Word}

theorem Checks.observed (h : e.Checks S p w) (hν : IsFreeBoundaryState betaChi ν) :
    (e.trial hν).Observed ν S p mesh w :=
  ⟨h.1, h.2.approximates hν⟩

theorem Covers.tests (h : e.Covers S p) (hν : IsFreeBoundaryState betaChi ν) :
    (e.trial hν).Tests ν S p mesh := by
  refine ⟨h.1.observed hν, fun n hn he l => ?_⟩
  obtain ⟨x, U, hx, hU, ht⟩ := h.2 n hn he l
  exact ⟨x, U, hx, hU, fun f hf hd hu => (ht f hf hd hu).observed hν⟩

theorem heat (e : Experiment ν) (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    ((e.trial hν).band j).heat = Mirror.reading e.mirror j :=
  Mirror.heat _ hν _

theorem Covers.measured (h : e.Covers S p) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)
    (hh : Tendsto (Mirror.reading e.mirror) atTop (𝓝 0)) : Rigid.Measured ν S p :=
  (h.tests hν).measured hν hS hp (hh.congr fun j => (e.heat hν j).symm)

theorem sparse {B : ℕ → ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ L : ℕ, ∀ᶠ n in atTop,
      ∑ i ∈ Finset.range L, Mirror.reading e.mirror (multiple (2 ^ i - 1) n) ≤ B L)
    (hb : Tendsto (fun L => B L / L) atTop (𝓝 0)) :
    (e.trial hν).Sparse := by
  apply Trial.sparse_of_bound _ hb
  simpa only [Trial.cost, heat] using h

theorem tracks {A : FieldLaw 2 → ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ (k : ℕ → ℕ) (Q : FieldLaw 2), Tendsto k atTop atTop →
      Tendsto (sample ν S p ∘ k) atTop (𝓝 Q) →
      Tendsto (Mirror.reading e.mirror ∘ k) atTop (𝓝 (A Q))) :
    (e.trial hν).Tracks ν S p A :=
  fun k Q hk hl => (h k Q hk hl).congr fun j => (e.heat hν (k j)).symm

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
