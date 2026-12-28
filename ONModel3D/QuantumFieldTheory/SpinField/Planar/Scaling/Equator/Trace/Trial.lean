module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Band

/-! A local finite-mesh test. Both magnetic motions see the same
spin tensor, the same counterterm and the same vacuum spectral sum.
The cutoff is removed after the mesh is refined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical ConformalFieldTheory Filter QFTInfra.Foundation
open scoped Topology

structure Trial where
  sensor : ℕ → ℕ → Sensor
  contact : ℕ → ℕ → ℝ
  band : ℕ → Band

namespace Trial

variable (t : Trial) (ν : Collision.State) (S : LatticeFamily) (p : RealTest)
    (a : ℕ → Spacing)

def shear (w : Word) (s j : ℕ) : ℝ :=
  Lattice.insert (law ν S (probeUnit ν S p) (a j)) w.label w.test (w.move.slide ∘ w.test) -
    (t.sensor s j).pairing ν S (probeUnit ν S p) (a j) w

def axial (w : Word) (s j : ℕ) : ℝ :=
  w.remainder (law ν S (probeUnit ν S p) (a j))
    ((t.sensor s j).diagonal ν S (probeUnit ν S p) (a j) w) (t.contact s j)

def Observed (w : Word) : Prop :=
  Tendsto (Function.uncurry (t.shear ν S p a w)) (atTop.curry atTop) (𝓝 0) ∧
    Approximates t.band (t.axial ν S p a w)

/-- In addition to the single probe pair, one patch suffices for each
high even word. No choice of scaling dimension is part of the test. -/
def Tests : Prop :=
  t.Observed ν S p a (Word.probe p) ∧
    ∀ n : ℕ, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2,
      ∃ (x : Config 2 n) (U : Set (Config 2 n)),
        Function.Injective x ∧ U ∈ 𝓝 x ∧
        ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) →
          FirstZero.Ball.Separate f →
          (∀ y : Config 2 n, (∀ i, y i ∈ tsupport ⇑(f i)) → y ∈ U) →
          t.Observed ν S p a (Word.time l f)

variable {t ν S p a} {k : ℕ → ℕ} {w : Word}

theorem Observed.small (h : t.Observed ν S p a w) (hk : Tendsto k atTop atTop)
    (hh : Tendsto (fun j => (t.band (k j)).heat) atTop (𝓝 0)) :
    Tendsto (fun z : ℕ × ℕ => t.shear ν S p a w z.1 (k z.2) +
      t.axial ν S p a w z.1 (k z.2)) (atTop.curry atTop) (𝓝 0) := by
  have hs : Tendsto (fun z : ℕ × ℕ => t.shear ν S p a w z.1 (k z.2))
      (atTop.curry atTop) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
    filter_upwards [eventually_curry_iff.mp (Metric.tendsto_nhds.mp h.1 ε hε)] with s hs
    exact hk.eventually hs
  have ha := (h.2.subseq hk).tendsto hh
  simpa only [zero_add] using! hs.add ha

end Trial
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
