module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Common

/-! The zeroth-order input to the common word profile is an ordinary cylinder probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent Meet.Green
open scoped Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base ℕ V (E →L[ℝ] ℝ)} {l : Filter ℕ} {n : ℕ → ℕ}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))}
    {D : Detector A X} {L : Transform V (E →L[ℝ] ℝ)} {H : FormalMultilinearSeries ℝ V V}
    {q : Letters A} {Q : Reading.Sample B q} {u₀ : E →L[ℝ] ℝ}
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}
    {Λ : Reading.Exhaustion} {a : ℕ → ℝ} {y : ℕ → X}

theorem Approach.initial (h : Approach l n t Z₀ H L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (i : ℤ) (S : Finset Site) (x : ↥S → A) (s : ℕ) (v : Fin 0 → X) :
    B.cylinders.words t r i S x s 0 v = entries (z s i) S x := by
  change signal t r i s 0 v (B.word S x) = _
  have hf : signal t r i s 0 v = t.law s i := by
    simp only [signal,FormalMultilinearSeries.add_apply,_root_.add_apply,
      ContinuousLinearMap.compFormalMultilinearSeries_apply',layer_apply,hs.zero,
      _root_.zero_apply,constFormalMultilinearSeries_apply_zero,
      ContinuousMultilinearMap.uncurry0_apply]
    change t.law s i + 0 = _
    rw [add_zero]
  rw [hf,h.law]
  exact (Z₀ s i).law_word S x

/-- Ordinary frequency convergence fixes the constant term. The positive
orders need neither a displacement scale nor a comparison with a fixed law. -/
theorem Approach.of_entries (b : Basis ι ℝ X) [l.NeBot] (h : Approach l n t Z₀ H L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (hr : Orbit.Motion l (reading V (B.cylinders.operator D)) r P)
    (hq : ∀ i S x, Tendsto (fun s => entries (z s i) S x) l (𝓝 (entries q S x))) :
    Limits l b (B.cylinders.words t r) (profile b B q P) := by
  have he (i : ℤ) (S : Finset Site) (x : ↥S → A) (v : Fin 0 → X) :
      Tendsto (fun s => B.cylinders.words t r i S x s 0 v) l (𝓝 (entries q S x)) :=
    (hq i S x).congr fun s => (h.initial hs i S x s v).symm
  have ht (i : ℤ) (S : Finset Site) (x : ↥S → A) (k : ℕ) (v : Fin k → X) :
      ∃ c, Tendsto (fun s => B.cylinders.words t r i S x s k v) l (𝓝 c) := by
    cases k with
    | zero => exact ⟨_,he i S x v⟩
    | succ k => exact positive hs _ i S x k v
  obtain ⟨p,hp⟩ := of_columns b (u := B.cylinders.words t r) ht
  have hc (i : ℤ) (x : Letter.Pattern A) : MvPowerSeries.constantCoeff (p i x) =
      Letter.frequency q x := by
    have hc := hp i x 0
    simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,series_zero] at hc
    exact tendsto_nhds_unique hc (he i x.1 x.2 (fun _ => 0))
  rw [← hp.profile_eq hr hc]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
