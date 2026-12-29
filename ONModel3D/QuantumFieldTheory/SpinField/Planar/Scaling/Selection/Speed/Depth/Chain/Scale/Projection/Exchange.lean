module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Advance

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open MeasureTheory StatisticalMechanics
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter
open Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2

private theorem average_sum {J : Type} [Fintype J] (D : Finset Site)
    (F : J → Observable) (hF : ∀ j, Continuous (F j)) :
    gibbsAverage D (∑ j, F j) = ∑ j, gibbsAverage D (F j) := by
  funext σ
  simp only [gibbsAverage, Finset.sum_apply]
  exact integral_finsetSum _ fun j _ =>
    (hF j).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Projecting each incoming signed law before the private update
gives the same projected parent law. -/
theorem exchange {A : Type} [Fintype A] {l m : ℕ}
    (K : Site → Word A m → Law A) (hl : 1 ≤ l) {P : Sensor A 0 l}
    (hp : ∀ i a, Continuous (fun σ => (P.read σ i).mass a))
    {V : Ω → A → ℝ} (hv : ∀ a, Continuous (fun σ => V σ a)) :
    Gain.advance m K P (Gain.Private.wall l V) = Gain.advance m K P V := by
  funext σ a
  let D := box (combine m l-1)
  let F (U : Ω → A → ℝ) (j : ↥(box m)) (b : A) : Observable :=
    ((fun τ => U τ b) ∘ StatisticalMechanics.shift (Block.center 0 l j.val)) * factor K P j b a
  have houtput (U : Ω → A → ℝ) :
      (fun τ => Gain.Private.output m K P U τ a) = ∑ j, ∑ b, F U j b := by
    funext τ
    simp only [Gain.Private.output, Gain.Private.differential, Gain.Private.rows, F,
      factor, Finset.sum_apply, Pi.mul_apply, Function.comp_apply]
  have hcont (U : Ω → A → ℝ) (hU : ∀ b, Continuous (fun τ => U τ b))
      (j : ↥(box m)) (b : A) : Continuous (F U j b) :=
    ((hU b).comp (continuous_shift _)).mul (factor_continuous K hp j b a)
  have haverage (U : Ω → A → ℝ) (hU : ∀ b, Continuous (fun τ => U τ b)) :
      gibbsAverage D (fun τ => Gain.Private.output m K P U τ a) =
        ∑ j, ∑ b, gibbsAverage D (F U j b) := by
    have hinner (j : ↥(box m)) : Continuous (∑ b, F U j b) := by
      simpa only [← Finset.sum_apply] using
        (continuous_finsetSum (Finset.univ : Finset A) fun b _ => hcont U hU j b)
    rw [houtput, average_sum D _ hinner]
    exact Finset.sum_congr rfl fun j _ => average_sum D _ (hcont U hU j)
  change gibbsAverage D (fun τ => Gain.Private.output m K P (Gain.Private.wall l V) τ a) σ =
    gibbsAverage D (fun τ => Gain.Private.output m K P V τ a) σ
  rw [haverage (Gain.Private.wall l V) (Gain.Private.wall_continuous hv), haverage V hv]
  refine congrFun (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_) σ
  exact (child l m hl j (hv b) (factor_continuous K hp j b a) (factor_outside K P j b a)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
