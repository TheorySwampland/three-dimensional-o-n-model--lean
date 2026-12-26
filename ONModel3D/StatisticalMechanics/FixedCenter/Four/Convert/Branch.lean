module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Rows
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Single

/-! Conditional on the spins and centers, every branch has its own
drifted planar Gaussian path. The single observation uses an ordinary
two-dimensional translated Gaussian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert

open Finset MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ : ℝ}

variable (G : Graph N V E)

theorem path_eq (Δ : ℝ) (q : Base N V E) (W : Mesh.Sample m (Index E)) :
    (G.path Δ (q,W)).2 =
      fun i => Polar.position Δ (G.drift q i) (rows (Branch E) (Fin 2) W i) := by
  funext i j
  simp only [Graph.path, Graph.Z, point, Polar.position, Polar.planar, X_rows]

variable [Fintype E]

theorem branch_preserving (m : ℕ) (Δ : ℝ) (q : Base N V E) :
    MeasurePreserving (fun W : Mesh.Sample m (Index E) => (G.path Δ (q,W)).2)
      (Mesh.law m (Index E) Δ) (Measure.pi fun i : Branch E => Polar.law m Δ (G.drift q i)) := by
  simp only [path_eq]
  exact (measurePreserving_pi _ _ (fun i : Branch E =>
    Polar.position_preserving m Δ (G.drift q i))).comp (rows_preserving (Branch E) (Fin 2) m Δ)

theorem Z_preserving (s : ℝ) (q : Base N V E) :
    MeasurePreserving (G.Z q s) (Mesh.step (Index E) s)
      (Measure.pi fun i : Branch E => Normal.gauss s (1 + (s:ℂ) * G.drift q i)) := by
  have h : MeasurePreserving (MeasurableEquiv.curry (Branch E) (Fin 2) ℝ)
      (Mesh.step (Index E) s) (Measure.pi fun _ : Branch E => Mesh.step (Fin 2) s) :=
    curry_preserving (Branch E) (Fin 2) (ProbabilityTheory.gaussianReal 0 s.toNNReal)
  exact (measurePreserving_pi _ _ (fun i : Branch E =>
    (Normal.shift s (1 + (s:ℂ) * G.drift q i)).comp (Polar.planar_preserving s))).comp h

variable [Fintype V]

theorem now_preserving (hΔ : 0 < Δ) (j : Fin m) :
    MeasurePreserving (fun ω => now ω (j.val+1)) (G.law m Δ) (G.snap (Polar.time Δ j)) := by
  classical
  have h : MeasurePreserving (fun W => Mesh.X W (j.val+1))
      (Mesh.law m (Index E) Δ) (Mesh.step (Index E) (Polar.time Δ j)) := by
    refine ⟨(Mesh.continuous_X _).measurable, ?_⟩
    rw [Mesh.map_X m (Index E) hΔ j.isLt, Polar.time, Nat.cast_succ]
  exact (MeasurePreserving.id G.pool).prod h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert
end
