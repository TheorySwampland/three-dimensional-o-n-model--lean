module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse

/-! Use the same generator in the reverse operator and recover the true forward block update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet MvPowerSeries
open UniqueCFT.Rigidity.Approx (taylor coeff_taylor letter counts)
open scoped Classical Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : Type*} {l : Filter σ} {b : Basis ι ℝ X}
    {u : ℤ → Reference.Expansion σ A X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}


open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent

variable [Fintype A] {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Cylinders A E}
    {t : Base σ V E} {r : σ → FormalMultilinearSeries ℝ X (Sequence (V × E))}
    {m : E →L[ℝ] ℝ} {D : Detector A X} {n : σ → ℕ}

open Reference.Substitution

variable {P : ℤ → FormalMultilinearSeries ℝ X (V × E)}

open Letter.Reverse

variable [MeasurableSpace A] {q : Letters A} {c : ℕ} {K : Channel c A}
    {W Y : Type*} [AddCommGroup W] [Module (MvPowerSeries ι ℝ) W]

/-- A reverse operator can be tested directly on the constant cylinder
embeddings. The displacement in that operator is the measured generator. -/
theorem Limits.reverse [l.NeBot] (h : Limits l b (B.words t r) p)
    (hr : Orbit.Motion l (reading V (B.operator D)) r P)
    (he : ∀ j x, constantCoeff (p j x) = Letter.frequency q x)
    {R : System (generator b (reading V (B.operator D)) P) Y W}
    {E₀ : Events A ι W} (hb : Bayes K R E₀) (hd : R.Decays)
    {u₀ : W} (hu : R.backward u₀ = u₀)
    (hv : ∀ (S : Finset Site) (x : ↥S → A), R.value (E₀.mark S x u₀) =
      C (entries q S x) + scalar b ((test V B ⟨S,x⟩).compFormalMultilinearSeries (P 0))) :
    p 1 = Letter.update K _ (p 0) := by
  have hz : p 0 = E₀.law R u₀ := by
    funext x
    rw [h.symbol hr 0,he]
    exact (hv x.1 x.2).symm
  have hc := hb.carries (generator_zero b hr) (generator_flat b hr) hd u₀ hu
  rw [← hz] at hc
  funext x
  exact (h.translate hr (fun j y => (he j y).trans (he 0 y).symm) 0 x).trans (hc x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
