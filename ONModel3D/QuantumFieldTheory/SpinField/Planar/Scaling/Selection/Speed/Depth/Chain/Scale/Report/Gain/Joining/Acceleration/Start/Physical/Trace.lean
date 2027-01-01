module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Scale

/-! The trace of the implementation at a valid location is precisely the printed insertion divided out of the corresponding sphere. -/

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

open Filter
open scoped Topology

def measured (Z : F.Solvable τ T d o W) (a : Wide) (x : (Fin d → ℝ) → Table.Map F.Tone)
    (D : Fin d → MvPowerSeries (Fin d) ℝ) (M : ℕ) (π : Reading (Separated.Quotient D M) J)
    (z : Fin d → J) (w : Flow.Family) (q : Flow.Sphere) :=
  (q.2.val^3)⁻¹ • (∑ j : Fin d,
    π (Letter.Period.Magnetic.Germ.sample D M (joint Z a x (Pi.single j 1) (w,q))) * z j)

include A

theorem measured_eq (h : SoundAt F T F.bound (w,q)) :
    measured Z a x D M π z w q = I w q.1 := by
  refine Eq.trans ?_ (normalized A h)
  unfold measured Joint.Density.atPlace Joint.Density.row
  refine congrArg ((q.2.val^3)⁻¹ • ·) (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (· * z i) (congrArg π (Slot.Grid.congr D M ?_))
  filter_upwards [joint_form Z A.analytic A.base] with t ht
  rw [ht (w,q) h,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,one_mul]
    rfl
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk,zero_mul]
  simp

theorem measured_site (h₁ : G.period = F.period) (h₂ : G.long = F.long) (h₃ : G.protect = F.protect)
    (hi : Passage.SiteInput G T K u r X w q) :
    measured Z a x D M π z w q = I w q.1 :=
  measured_eq A (sound A.ample A.fit A.placement h₁ h₂ h₃ hi)

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
