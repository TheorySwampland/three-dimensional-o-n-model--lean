module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Partition

/-! A trajectory satisfying the tuning bounds stays in the ball
where the finite gas identities hold. Multiply the three separate
identities before comparing them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

variable {V : ℕ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    {b d σ N r C L H ε u ρ : ℝ} {m j : ℕ}

namespace Tower

variable {a : Schedule} {s : ∀ j, State (V j)}

theorem compared (w : Tower V m a.r C a.L) (hd : a.d₀ ≤ d) (hc : C ≤ a.C)
    (hn : ∀ j ≤ m, (w.count j : ℝ) ≤ a.N * (a.b^3)^(m-j))
    (hs : w.Runs s) (ht : Trajectory s w.sign m a.r a.C a.L a.H (a.u d) a.ρ a.ε) :
    a.Compared d m (w.Z 0 (s 0).X) (w.Z 0 (s 0).B) (w.Z 0 (s 0).Y) := by
  let v := w.enlarge hc
  have hb (j : ℕ) (hj : j ≤ m) := v.sizes ht (a.estimates hd) hj
  refine a.compare hd ht w.count w.P hn v.scalar ?_ ?_ ?_
  · exact w.product (fun i => (s i).X) (fun i hi => congrArg State.X (hs i hi))
      (fun i hi => (hb i hi).1)
  · exact w.product (fun i => (s i).B) (fun i hi => congrArg State.B (hs i hi))
      (fun i hi => (hb i hi).2.1)
  · exact w.product (fun i => (s i).Y) (fun i hi => congrArg State.Y (hs i hi))
      (fun i hi => (hb i hi).2.2)

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
