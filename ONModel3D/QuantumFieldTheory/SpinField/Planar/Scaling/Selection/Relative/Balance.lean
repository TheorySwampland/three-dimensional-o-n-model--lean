module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Limit

/-! A two-mark criterion on the actual letter process. It uses one
finite stencil per order and refinement. The ordinary law fixes the
constant pair. On the remaining coefficients only the commutation
defect of the stochastic update is tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference Module MvPowerSeries Filter
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (origin residue evaluate)
open scoped Topology

variable {A ι : Type} [Fintype A] [MeasurableSpace A] {c : ℕ}
    {K : Channel c A} {p : Pattern A → MvPowerSeries ι ℝ} {F : ι → MvPowerSeries ι ℝ}
    {B : ι → ι → ℝ} {q : Letters A} {hz : ∀ i, constantCoeff (F i) = 0}

def Balanced (K : Channel c A) (q : Letters A) (p : Pattern A → MvPowerSeries ι ℝ)
    (F : ι → MvPowerSeries ι ℝ) (hz : ∀ i, constantCoeff (F i) = 0) (B : ι → ι → ℝ) : Prop :=
  ∀ M : ℕ, ∃ H : ℕ → Kernel A (QuotientRing ι F M),
    (∀ i j, Tendsto (fun s => ((H s).changeRing (residue F M hz).toRingHom).pair (frequency q)
      (origin ι ∘ variation p i) (origin ι ∘ variation p j)) atTop (𝓝 (B i j))) ∧
    ∀ n ≤ M, ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n, ∀ i j, ∀ L : Dual ℂ (Jet ℂ n),
      Tendsto (fun s => L (ψ ((H s).defect K p i j)).val) atTop (𝓝 0)

variable [Fintype ι]

theorem Balanced.pairing (h : Balanced K q p F hz B)
    (hp : ∀ x, constantCoeff (p x) = frequency q x) (hc : Carries K p F) :
    FormalPairingTest (fun i => complexSeries ι (F i)) (fun i j => (B i j : ℂ)) := by
  apply Limits.pairing
  intro M
  obtain ⟨H,hH,h₁⟩ := h M
  refine ⟨fun s => (H s).lift p,?_,?_⟩
  · intro i j
    simp only [Kernel.constant_lift _ hz,show origin ι ∘ p = frequency q from funext hp]
    exact (Complex.continuous_ofReal.tendsto _).comp (hH i j)
  intro n hn φ hl hf i j L
  simp only [Kernel.skew _ hc hz hn φ hl hf]
  exact h₁ n hn (evaluate F M φ hn hl hf) i j L

omit [Fintype ι] in
theorem Balanced.symmetric (h : Balanced K q p F hz B) (i j : ι) : B i j = B j i := by
  obtain ⟨H,hH,_⟩ := h 0
  exact tendsto_nhds_unique ((hH i j).congr (fun _ => Kernel.pair_swap _ _ _ _)) (hH j i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
