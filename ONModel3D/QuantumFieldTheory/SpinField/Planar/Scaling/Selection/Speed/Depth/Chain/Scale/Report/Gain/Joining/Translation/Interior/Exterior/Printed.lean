module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Measure
public import Mathlib.LinearAlgebra.Dimension.Free

/-! Apply the stationary high-table estimates to the actual printed word and the pulse, using one real basis of its full finite jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Network Network.Flow
open Network.Flow.Room (Proper Avoids Enclosure around_power)
open Network.Flow.Mark (Book)
open Network.Flow.Joint.Density (Actual Reading atPlace lifted)
open QFTInfra.Foundation (Point radius)
open Letter.Period
open Acceleration.Start
open Acceleration.Start.Transfer (amount)
open Acceleration.Start.Realization
open scoped Classical

variable {κ τ J : Type} [CommRing J] [Algebra ℝ J]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F G : Frame κ} {T : Tuning κ} {o : F.Tables} {W : Flow.Family → ℝ} {d : ℕ}
    {η : Wide} {D : Fin d → MvPowerSeries (Fin d) ℝ} {M : ℕ}
    {π : Reading (Separated.Quotient D M) J} {z : Fin d → J}
    {S : F.Solvable τ T d o W} {b : Book κ}
    {L : Mark.Space J →ₗ[J] J} {P : Module.End J (κ → J)}
    {χ : ℝ → J} {I : Flow.Family → Point 2 → J}

variable (t : Grade.Gain F o) {x : (Fin d → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (hb : x 0 = F.slice t.sheet η.width)
    (hr : G.ratio.val = F.ratio.val) (hc : t.a*F.cost ≤ G.cost)

set_option maxHeartbeats 1500000

open Scaling.Selection.Letter.Period.Magnetic.Insertion
variable [FiniteDimensional ℝ J] (D₁ : Matrix κ κ J)
    (K : Point 2 → Mark.Space J →ₗ[J] J)
local notation "I₀" => Chain.field b L P D₁ K F
local notation "Z₀" => Joint.Density.word D M π o η (t.down ∘ x)
variable (A : Actual S η (t.down ∘ x) D M π z b L P χ (Chain.field b L P D₁ K F))

include hx hb hr hc A

theorem printed_decay (hη : η.val ≤ 1/2) (μ : Module.Dual ℝ J)
    (hK : ∀ ν : Module.Dual ℝ J, ∃ R B : ℝ, 1 ≤ R ∧ 0 ≤ B ∧ ∀ (i k : κ) (g : Flow.Sphere),
      g.1 = 0 → ∀ y : Point 2, R*g.2.val ≤ QFTInfra.Foundation.radius y →
        |ν (K y (b.front J g i) * Book.entry P i k)| ≤ B*g.2.val^3*(QFTInfra.Foundation.radius y)⁻¹^6) :
    Decays F G η t.a I₀ μ := by
  let e := Module.finBasis ℝ J
  obtain ⟨C,hC,hI⟩ := source_bound t hx hb hr hc A μ
  refine uniform_point b L P D₁ K μ (coordinate_pair (Z := Z₀) μ e) hr A.fit t.one hη
    (fun l => ?_) (fun l => hK (channel μ e l)) A.printed A.ends A.placement hC hI (silent t A)
  exact Estimate.word_bound D M π t η hx hb hr hc (e.coord l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
