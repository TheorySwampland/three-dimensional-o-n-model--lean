module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Recursion

/-! The two endpoint contractions of the sampled inverse are precisely
the coefficients of the physical chain opening. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open Network Network.Flow Network.Flow.Joint Network.Flow.Joint.Density
open Network.Flow.Mark (Trace Book)
open Letter.Period
open Filter
open scoped Topology Classical

variable {κ τ J : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [CommRing J] [Algebra ℝ J]
    {F : Network.Flow.Frame κ} {o : F.Tables} {r : ℕ} {N : Tuning κ} {V : Family → ℝ}
    (G : F.Solvable τ N r o V) {η : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient Z M) J)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o η.width)

local notation "R₀" => Separated.Quotient Z M

include hx h₀

set_option maxHeartbeats 1200000 in
theorem clamp_read (q : Fin F.ends.count × Fin F.ends.count) :
    π (read o η x Z M (F.clamp G.twin rfl) q) =
      Chain.clamp F (fun i j => π (read o η x Z M G.twin (i,j))) q := by
  erw [Network.Flow.Frame.clamp,summed Z M π hx h₀,Chain.clamp]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [Density.constant Z M π _ _ (analytic o η hx h₀ (F.charge G.twin rfl) (q.2,j))
    (F.ends.left j q.1) (fun z => mul_comm _ _),Algebra.smul_def,mul_comm]
  refine congrArg (· * algebraMap ℝ J (F.ends.left j q.1)) ?_
  change π (read o η x Z M (F.charge G.twin rfl) (q.2,j)) = _
  erw [Network.Flow.Frame.charge,summed Z M π hx h₀]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Density.constant Z M π _ _ (analytic o η hx h₀ G.twin (i,j))
    (F.ends.right i q.2) (fun z => mul_comm _ _),Algebra.smul_def,mul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
