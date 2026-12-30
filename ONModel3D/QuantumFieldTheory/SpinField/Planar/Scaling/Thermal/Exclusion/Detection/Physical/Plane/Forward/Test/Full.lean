module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Selected

/-! A single forecast accuracy and a common tail bound suffice
for all tests of the patch together with the remote table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

variable {I : Finset Site} {L B K A Y D : Set Site} {P : Pair} {d M : ℝ}
    {S : Type} [Fintype S] {Z : S → Reading}

theorem trial_limit (P : Pair) (L B K : Set Site) (hz : Split Z)
    (F : ℕ → Reading) (X : Reading) (hf : ∀ n, Valid (F n))
    (ht : ∀ᵐ σ ∂(normalizedLaw (fieldMeasure P)).toMeasure + replaced B K,
      Tendsto (fun n => F n σ) atTop (𝓝 (X σ))) :
    Tendsto (fun n => trialError P L B K Z (F n)) atTop (𝓝 (trialError P L B K Z X)) := by
  obtain ⟨h₁,h₂⟩ := ae_add_measure_iff.mp ht
  refine tendsto_finsetSum Finset.univ fun s _ => ?_
  have ha := reading_limit (μ := (normalizedLaw (fieldMeasure P)).toMeasure)
    (X := fun σ => Z s σ * X σ) (fun n => (hz.1 s).mul (hf n))
    (h₁.mono fun σ hσ => hσ.const_mul (Z s σ))
  have hb := report_limit L ((unit_valid P).mul (hz.1 s)) hf h₂
  exact (ha.sub (hb.const_mul (sourceScale P))).abs

def Forecast (A K Y : Set Site) (Z : S → Reading) (d : ℝ) : Prop :=
  ∀ C : Finset Site, (C : Set Site) ⊆ Y → Oracle A K (C : Set Site) Z d

theorem Layout.full (h : Layout I L B K A) (hm : 0 < ((fieldMeasure P).mass : ℝ))
    (hu : DependsOn (unitSource P) (I : Set Site))
    (ho : Forecast A K Y Z d) (hz : Split Z) (hw : ∀ s, DependsOn (Z s) (I : Set Site)ᶜ)
    (hY : Y ⊆ B) (hD : D ⊆ L ∪ Y) (hM : 0 < M)
    (X : Reading) (hx : Valid X) (hd : DependsOn X D) :
    let v := refresh I (unitSource P)
    let c := sourceScale P
    trialError P L B K Z X ≤ M*d + 2*(c * ∫ σ, v σ * above M c v σ ∂vacuum) := by
  refine extend_test L Y _ (trial_limit P L B K hz) ?_ hx (hd.mono hD)
  intro C hC T _ _ _ g F hg hG hF hL
  exact h.selected hm hu (ho C hC) hz hw (hC.trans hY) hM hg hG hF hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
