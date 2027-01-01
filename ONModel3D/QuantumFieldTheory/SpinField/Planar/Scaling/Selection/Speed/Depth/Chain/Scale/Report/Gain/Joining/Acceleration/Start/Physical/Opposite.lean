module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Around

/-! On the opposite side use the same radius for a whole marked sphere. Pointwise soundness makes the replacement valid before integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Physical

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {q q' : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Letter.Period Letter.Period.Magnetic.Germ
open Network.Flow.Mark (Book)
open Network.Flow.Joint.Density (Actual Reading atPlace lifted)

variable {τ J : Type} [CommRing J] [Algebra ℝ J]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {o : F.Tables} {W : Flow.Family → ℝ} {d : ℕ}
    {x : (Fin d → ℝ) → Table.Map F.Tone}
    {D : Fin d → MvPowerSeries (Fin d) ℝ} {M : ℕ}
    {π : Reading (Separated.Quotient D M) J} {z : Fin d → J}
    {Z : F.Solvable τ T d o W} {b : Book κ}
    {L : Mark.Space J →ₗ[J] J} {P : Module.End J (κ → J)}
    {χ : ℝ → J} {I : Flow.Family → Point 2 → J}

variable (A : Actual Z a x D M π z b L P χ I)
local notation "H₀" => atPlace a x D M π z Z.density

variable (h₁ : G.period = F.period) (h₂ : G.long = F.long) (h₃ : G.protect = F.protect)
    (h : Ample G T K) (hs : Start.Contact.Setup G T u)

include A h₁ h₂ h₃

variable {p : Transfer.Shell.Root} {B : Transfer.Pair G}
    (hw : Carrier G u r X p.2.2) (hm : IsMark p.2.2 p.2.1)

include h hs hw hm

theorem opposite {y : Point 2} (hy : (p,y) ∈ Seam.Opposite.domain G T B) :
    let v := Seam.outer G B p
    let q := Passage.edge G T (Seam.sphere G p) y
    let q' := F.around T.fine v y
    (q.2.val^3)⁻¹ • H₀ (v,q) = (q'.2.val^3)⁻¹ • H₀ (v,q') :=
  around A h₁ h₂ h₃ (Seam.Opposite.input h hs hw hm hy)
    ((Seam.pane hs.fit hw hm false).avoids h.margins hs.fit (b := B.2) hy)

open MeasureTheory

theorem integral (B : Transfer.Pair G) (μ : Module.Dual ℝ J) :
    let S := {y : Point 2 | (p,y) ∈ Seam.Opposite.domain G T B}
    let v := Seam.outer G B p
    (∫ y in S, μ (((Passage.edgeUnit G T (Seam.sphere G p)).val^3)⁻¹ •
      H₀ (v,Passage.edge G T (Seam.sphere G p) y))) =
    ∫ y in S, μ (I v y) := by
  intro S v
  have hS : MeasurableSet S :=
    (Seam.Opposite.measurable_domain G T B).preimage measurable_prodMk_left
  refine setIntegral_congr_fun hS fun y hy => ?_
  exact congrArg μ (site A h₁ h₂ h₃ (Seam.Opposite.input h hs hw hm
    (show (p,y) ∈ Seam.Opposite.domain G T B from hy)))

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
