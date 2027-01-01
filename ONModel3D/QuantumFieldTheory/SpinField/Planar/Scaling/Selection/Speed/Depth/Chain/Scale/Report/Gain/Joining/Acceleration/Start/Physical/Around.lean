module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Mass

/-! On the bulk region the capped radius and the original physical radius read the same insertion. The contact shell already uses the physical center. -/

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

theorem around (hi : Passage.SiteInput G T K u r X w q)
    (hy : Avoids G T w q.1) :
    let q' := F.around T.fine w q.1
    (q.2.val^3)⁻¹ • H₀ (w,q) = (q'.2.val^3)⁻¹ • H₀ (w,q') := by
  have hq := sound A.ample A.fit A.placement h₁ h₂ h₃ hi
  rw [Avoids,h₁] at hy
  exact rescale A hq (A.ample.around A.fit A.placement hq.proper hy) rfl

open Network.Volume (Space)
include h hs

theorem bulk {c : ℝ} (hb : Transfer.Bulk.Size G u r c)
    (hw : Carrier G u r X w) {y : Space} (hy : (w,y) ∈ Transfer.Bulk.domain G T) :
    let q' := F.around T.fine w (WithLp.ofLp y)
    Transfer.Bulk.mass G T c w y • H₀ (w,Transfer.Bulk.ball G T c w y) =
      (q'.2.val^3)⁻¹ • H₀ (w,q') :=
  around A h₁ h₂ h₃ (Transfer.Bulk.site_input h hs hb hw hy)
    (h.margins.avoids (s := (WithLp.ofLp y,Frame.unit.2)) hy)

theorem shell {p : Transfer.Shell.Root} {y : Point 2}
    (hw : Carrier G u r X p.2.2) (hm : IsPoint p.2.2 p.2.1)
    (hy : ((p,n),y) ∈ Transfer.Shell.domain G T) :
    let v := Transfer.Shell.word G T (p,n)
    let q := (Transfer.Shell.location G T ((p,n),y)).2.2
    (q.2.val^3)⁻¹ • H₀ (v,q) = I v y :=
  site A h₁ h₂ h₃ (Transfer.Shell.input h hs hw hm hy)

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
