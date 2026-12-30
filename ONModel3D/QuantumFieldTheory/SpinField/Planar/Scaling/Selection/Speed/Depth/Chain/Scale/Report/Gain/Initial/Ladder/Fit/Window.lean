module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cell.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Unit

/-! All intermediate multipliers can be tested in one joint
neighborhood. Alignment is automatic from the first positive time
onward and need not be imposed on that neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open Critical Filter MeasureTheory NonGaussian Stress
open Meet.Restart
open Recovery.Layer.Match.Stair (multiplier)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ s : ℝ} {c : Spacing}

def Scales (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ s : ℝ) (m l : ℕ) :=
  ∀ n ≤ m, |multiplier ν n l ((width n:ℝ)^Δ) - 1| ≤ s

theorem scales_joint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hΔ : ConformalLaw Q Δ)
    (hc : (joint hν S p Q c).NeBot) (hs : 0 < s) (m : ℕ) :
    ∀ᶠ l in joint hν S p Q c, Scales ν Δ s m l := by
  have h : ∀ᶠ l in joint hν S p Q c, ∀ i : Fin (m+1),
      |multiplier ν i l ((width i:ℝ)^Δ) - 1| ≤ s := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hh := (Tagged.visits hν hS hp hQ hΔ hc i 0).2.eventually
      (Metric.ball_mem_nhds 1 hs)
    filter_upwards [hh] with l hl
    exact ((Real.dist_eq _ _).symm.trans_le (Metric.mem_ball.mp hl).le)
  exact h.mono fun _ hl n hn => hl ⟨n,Nat.lt_succ_of_le hn⟩

theorem aligned_radius {q r m : ℕ} (hm : Cell.Aligned q r m) (L : ℕ) :
    ∀ᶠ i in atTop, Cell.Aligned q r (radius m L i) := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact hm.right (radius m L i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
