module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Independent

/-! On every finite plain input the joint chart evaluation is the original correlation of the word and its reflected copy. No positivity assertion enters the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open Finset Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Atlas (north north_norm openDomain)
open Mixed (leg lift)
open Mixed.Magnetic (allowed allow_mul)
open Mixed.Magnetic.Raw (agree)
open Lens (pole)

variable {κ ι ι' : Type} [Fintype κ] {F : Frame κ} {c : Point 2} {r : ℝ}
    {o : F.Tables} {l : Grade.Gain F o} {b : Book κ} {η : Wide} {C A Δ : ℝ}
    (p : Grade.Raw l b η C A Δ) (v : Lens.View F c r) {z : Atlas.Space}

theorem read (hz : ‖z‖ = 1) {x : Space ℝ} (hx : x ∈ allowed ℝ north v.axis)
    (hm : move v x ∈ allowed ℝ north z) : p.L (into v z true x) = p.L x := by
  have ha := (agree p.exchangeable p.continuous p.conformal north_norm v.norm_axis).apply hx
  have hb := (agree p.exchangeable p.continuous p.conformal north_norm hz).apply hm
  exact hb.trans ((Grade.Raw.law_similar p.exchangeable p.conformal v.pose _).trans ha)

theorem pair [Fintype ι] [Fintype ι'] (hz : ‖z‖ = 1)
    {u : ι → Leg} {x y : ι' → Leg}
    (hu : ∀ i, (u i).1 ≠ v.pole) (hx : ∀ i, (x i).1 ≠ c)
    (ha : ∀ i, (x i).1 ≠ v.pole) (hb : ∀ i, (y i).1 ≠ v.pole)
    (he : ∀ i, Reflected c r (x i) (y i))
    (hm : ∀ i, (side v (u i)).1 ∈ openDomain north z)
    (hn : ∀ i, (side v (y i)).1 ∈ openDomain north z) :
    p.L (into v z true (product u) * into v z false (product x)) =
      p.L (product u * product y) := by
  rw [← reflected_product v z hx ha hb he,← map_mul]
  refine read p v hz (allow_mul (native v hu) (native v hb)) ?_
  rw [map_mul]
  exact allow_mul (moved v hm) (moved v hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
