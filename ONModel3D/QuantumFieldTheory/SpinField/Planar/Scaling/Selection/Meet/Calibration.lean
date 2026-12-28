module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Description

/-! From the odd spectral projections, one-sided expansion and
actual terminal experiments to a reusable ordinary slot in a cut graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open WordJet

variable {ι : Type*} {l : Filter ι} {a z : ι → ℝ} {t : ℕ → ι → Table}
    {b C ℓ₀ σ θ K L B d : ℝ}

/-- The same finite-depth terminal words supply the directional series,
the true stationary reading and the ordinary point value. The cost in
the graph window does not depend on the chosen depth multiple. -/
theorem ordinary (ha : PositiveScale l a) (hb : 1 < b) (hs : 0 < σ) (hl : 0 < ℓ₀)
    (hk : 0 ≤ K) (hL : 0 ≤ L) (hθ : 0 < θ) (hd : 1 ≤ 2*d) (hℓ : 1 ≤ ℓ₀*d)
    (hB : 1 ≤ B) (hn : ∀ᶠ D in atTop, ∀ᶠ s in l, ((t D s).legs.card : ℝ) ≤ C * window a s)
    (he : ∀ᶠ D in atTop, ∀ᶠ s in l,
      Experiment (t D s) (z s) (depth a D s) (C * window a s) b ℓ₀ σ θ K L B)
    (hc : ∀ᶠ D in atTop, Comparison l a (t D) D (2*d*B)) :
    ∀ᶠ D in atTop, Graph.Ordinary l a
      (fun s => Graph.magnetic (t D s) (z s) (2*(2*d*B)))
      (C * log (2*(2*d*B)*(1+legCost K L))) (2*log b/3*σ) D := by
  have hr := restored ha hb hs hl hk hL hθ hd hℓ hB hn he
  filter_upwards [hr,hn,hc] with D h₁ h₂ h₃
  exact ⟨t D,z,C,2*d*B,legCost K L,
    h₃.word ha (one_le_mul_of_one_le_of_one_le hd hB)
      (legCost_nonneg hk hL) h₂ h₁, le_rfl, Eventually.of_forall fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
