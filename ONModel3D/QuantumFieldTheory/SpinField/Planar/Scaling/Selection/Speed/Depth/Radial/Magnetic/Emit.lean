module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Emission

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic

open Filter Module Reference Meet
open Terminal Letter Chain.Scale
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open scoped Topology Chain.Scale.Nearby

variable {ι A α β : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Observation ι α} {O : Observation ι β}
    {F : ι → MvPowerSeries ι ℝ} {p : α → MvPowerSeries ι ℝ}
    {W : ℝ → α → ℝ} {C : ℝ}

/-- Use the quotient equation with the actual derivative labels.
The table weight is chosen before the moving observations. It also
pays for the prefixes used in the comparison reports. -/
theorem emit (B : Reading.Tests A E) (Λ : Reading.Exhaustion)
    (w : ℕ → ℕ → ℝ) (z : Letter.Pattern A → α) (hC : 0 < C)
    (hD : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → ∀ x i,
      W b (T.shift x i) ≤ C/(b-a) * W a x)
    (hW : ∀ a, 0 ≤ a → a ≤ 1 → ∀ x, ‖T.seed x‖ ≤ W a x)
    (h : Equation.OnQuotients T F p)
    (hO : Period.Discrete F O) (hg : Branch.Growth O)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0) :
    ∃ c : Letter.Pattern A → ℝ,
      (∀ x, 0 < c x) ∧ (∀ x, c x ≤ 1) ∧ (∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1) ∧
      Tendsto (fun x => c x * ‖B.word x.1 x.2‖) cofinite (𝓝 0) ∧
      (∀ k, ∃ D ≥ (0:ℝ), ∀ x,
        c x * (∑ n ∈ Finset.range (Cost.depth Λ x), |w k n| ^ k) ≤ D) ∧
      ∃ Z : (ι → ℝ) → Nearby.TableSpace A, AnalyticAt ℝ Z 0 ∧
        ∀ x, complexSeries ι (MvPowerSeries.C (c x) * p (z x)) - scalar (fun v => Z v x) ∈
          forceIdeal (fun i => complexSeries ι (F i)) := by
  obtain ⟨c,hc,hc',hb,ht,hp,hw⟩ := Cost.choose B Λ w (fun x => W 0 (z x))
  have hh := Charge.bounded T z c hc hp hC hD hW
  exact ⟨c,hc,hc',hb,ht,hw,
    hh.emit (Equation.jets h) hO hz hd hg (P := p ∘ z) (fun x => Equation.agrees h (z x))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic
end
