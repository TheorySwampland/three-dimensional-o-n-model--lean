module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Sound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Actual

/-! The measured response divided by the cube of the radius is independent of the chosen clear sphere at the same center, including in the finite quotient. -/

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

include A

theorem normalized (h : SoundAt F T F.bound (w,q)) :
    (q.2.val^3)⁻¹ • H₀ (w,q) = I w q.1 := by
  rw [A.sound h,lifted,inv_smul_smul₀ (pow_pos q.2.property 3).ne']

theorem rescale (h : SoundAt F T F.bound (w,q)) (h' : SoundAt F T F.bound (w,q'))
    (he : q.1 = q'.1) :
    (q.2.val^3)⁻¹ • H₀ (w,q) = (q'.2.val^3)⁻¹ • H₀ (w,q') := by
  rw [normalized A h,normalized A h',he]

theorem site (h₁ : G.period = F.period) (h₂ : G.long = F.long) (h₃ : G.protect = F.protect)
    (hi : Passage.SiteInput G T K u r X w q) :
    (q.2.val^3)⁻¹ • H₀ (w,q) = I w q.1 :=
  normalized A (sound A.ample A.fit A.placement h₁ h₂ h₃ hi)

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
