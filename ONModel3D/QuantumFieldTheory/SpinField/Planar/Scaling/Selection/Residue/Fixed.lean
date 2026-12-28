module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Leading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc

/-! Choose a single analytic force before testing any sequence of visits.
At every such visit it reads the actual drift through the first nonzero
coefficient on each arc, while the table is read strictly below that
order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Module Filter UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc Residue.Fixed Residue.Restriction
open scoped Topology

universe u v

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {X σ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (b : Basis ι ℝ X) {B : X →L[ℝ] X →L[ℝ] ℝ} {F : ι → MvPowerSeries ι ℂ}
  {h : κ → (ι → ℝ) → ℝ} {l : Filter σ} [l.NeBot]
  {r : σ → FormalMultilinearSeries ℝ X X}

theorem FormalPairingTest.exists_compatible
    (ht : FormalPairingTest F (fun i j => (B (b j) (b i) : ℂ)))
    (hp : ∀ x : X, x ≠ 0 → 0 < B x x)
    (hr : Converges l b F r)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hh : ∀ k, AnalyticAt ℝ (h k) 0)
    (hint : ∀ k, Dependent F (scalar (h k)))
    (hgen : ∀ x, Dependent F x → x ∈ Ideal.span (Set.range fun k => scalar (h k))) :
    ∃ f : X → X, AnalyticAt ℝ f 0 ∧ Relative (fun _ => B) f ∧
      (∃ K > (0:ℝ), ∀ᶠ x in 𝓝 (0:X),
        ‖fun k => h k (b.equivFunL x)‖ ≤ K * ‖f x‖ ∧
        ‖f x‖ ≤ K * ‖fun k => h k (b.equivFunL x)‖) ∧
      ∀ {τ : Type u} {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
        {k : Filter τ} {Z : X → V} {raw : τ → FormalMultilinearSeries ℝ X V}
        {a : τ → FormalMultilinearSeries ℝ X X},
        Converges k b F a → Stationary k b F Z raw → Limits k Z f raw a := by
  obtain ⟨f, hf, hB, hm, _, hb⟩ := ht.exists_replacement b hp hr.real hz hd hh hint hgen
  refine ⟨f, hf, hB, hb, ?_⟩
  intro τ V _ _ k Z raw a h₁ h₂
  exact h₁.limits h₂ hf hint hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
