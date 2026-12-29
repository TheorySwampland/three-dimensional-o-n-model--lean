module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! Erasing a magnetic band contracts every bounded local reading in
the prediction of a larger wall, by any power below the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (low)
open Eliminate.Wall (Test Outer row channel erase erase_price erase_pair)
open scoped Topology Ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {Δ K C D A q b : ℝ}
    {κ : Type} [Fintype κ]

/-- One ratio serves every late wall and every input at once, including
inputs of vanishing prediction. -/
theorem contract [FiniteDimensional ℝ (low Q Δ q)]
    (s : Letter.Packet.Field.Radial.System Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K) (hq : 0 ≤ q) (hb : b < q)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) :
    ∀ᶠ B : ℕ in atTop,
      ∀ (e : OrthonormalBasis κ ℝ (low Q Δ q)) (r : ℕ → ℕ)
        (F : ∀ i, κ → Test (r i)) (G : ℕ → κ → Outer)
        (g : space Q Δ →L[ℝ] low Q Δ q), Tendsto r atTop atTop →
        (∀ᶠ i in atTop, ∑ j, prediction (F i j).val (r i) ≤ A) →
        (∀ᶠ i in atTop, IsUnit (channel e ν (F i) (G i)) ∧
          ‖(channel e ν (F i) (G i))⁻¹ʳ‖ ≤ 2) →
        ‖g‖ ≤ 2 → (B:ℝ)^q * ‖g - (low Q Δ q).orthogonalProjectionOnto‖ ≤ 1 →
        Relay ν e r G g K C D →
        ∀ᶠ i in atTop, ∀ X : Test (r i),
          prediction (erase e ν (F i) (G i) X).val (B*r i) ≤ (B:ℝ)^(-b) * prediction X.val (r i) := by
  let M := 1 + (2*(2*C+1))*A
  have hM : 0 < M := by unfold M; positivity
  filter_upwards [transfer (Q := Q) (Δ := Δ) hν hK hq hb (mul_nonneg hC hM.le)
    (mul_nonneg hD hM.le) M] with B hB e r F G g hr hf hi hg hd h

  choose X hx hx' using fun i =>
    Eliminate.Wall.worst (R := B*r i) (erase e ν (F i) (G i)) ((B:ℝ)^(-b))
  let Z := fun i => erase e ν (F i) (G i) (X i)
  have hz : ∀ᶠ i in atTop, prediction (Z i).val (r i) ≤ M := by
    filter_upwards [hf,hi,h.bounded hr hg] with i hu hv hw
    exact erase_price e hu hv.2 (hx i) (hw (X i) (hx i))
  have he : ∀ᶠ i in atTop, row e ν (r i) (G i) (Z i) = 0 :=
    hi.mono fun i h' => erase_pair e ν (F i) (G i) h'.1 (X i)
  have hs : ∀ᶠ i in atTop, IsBoundedObservable (Z i).val ∧
      DependsOn (Z i).val (box (r i) : Set Site) ∧ prediction (Z i).val (r i) ≤ M :=
    hz.mono fun i hp => ⟨(Z i).property.1,(Z i).property.2,hp⟩
  exact (hB hr hs s hd (h.reflected hM hz he)).mono fun i => hx' i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height
end
