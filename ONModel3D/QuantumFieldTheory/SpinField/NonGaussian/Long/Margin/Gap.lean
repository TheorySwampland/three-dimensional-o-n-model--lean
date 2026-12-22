module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Damage
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Average.Background
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Box

/-! Measure the shortage of the finite inner window by the ordered sum of the planar four-point deficits. Coincident vertices remain in all four sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin

open Filter MeasureTheory Threshold Bridge
open Bridge.Prediction (observedSites mem_observedSites region mem_region)
open Bridge.Chain (flat mag probe damage family)
open Bridge.Chain.Projection (shortage)
open Relative (points duration duration_pos)
open Relative.Probe (frame frame_span lifted_points frame_outside frame_inside points_in points_total)
open Critical (Spacing)
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open StatisticalMechanics.PhaseDiagram.XY (freeState freeLaw)
open scoped Topology ENNReal Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2} {Λ : Finset Site}
    {q : ↥Λ → ℝ} {D Y : Finset ↥Λ} {a b : ↥Λ} {o z x y : Site}
    {i j d k n L R : ℕ} {ρ c C γ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

def quad {I : Type} (D : Finset I) (f : I → I → I → I → ℝ) :=
  ∑ i ∈ D, ∑ j ∈ D, ∑ k ∈ D, ∑ l ∈ D, f i j k l

def finite (Λ : Finset Site) (o z x y : Site) :=
  freeResponse betaChi_pos.le Λ o x * freeResponse betaChi_pos.le Λ z y +
    freeResponse betaChi_pos.le Λ o y * freeResponse betaChi_pos.le Λ z x -
    fourPoint (freeLaw betaChi Λ) o z x y

theorem quad_points (D : Finset ↥Λ) (f : Site → Site → Site → Site → ℝ) :
    quad (points D) f = quad D (fun i j k l => f i.val j.val k.val l.val) := by
  unfold quad
  simp only [points_total]

theorem pairings {I : Type} (S : Finset I) (f : I → I → ℝ) (h : I → I → I → I → ℝ) :
    quad S (fun i j k l => f i k * f j l + f i l * f j k - h i j k l) =
      2 * (∑ i ∈ S, ∑ j ∈ S, f i j)^2 - quad S h := by
  let Z i := ∑ j ∈ S, f i j
  have hp (i j) : ∑ k ∈ S, ∑ l ∈ S, f i k * f j l = Z i * Z j :=
    (Finset.sum_mul_sum _ _ (f i) (f j)).symm
  have hs (i j) : ∑ k ∈ S, ∑ l ∈ S, f i l * f j k = Z i * Z j :=
    Finset.sum_comm.trans (hp i j)
  simp only [quad,Finset.sum_sub_distrib,Finset.sum_add_distrib,hp,hs]
  rw [two_mul,sq,Finset.sum_mul_sum]

theorem raw_four (D : Finset ↥Λ) :
    Chain.raw G (flat D) 2 1 =
      quad D (fun i j k l => fourPoint (freeLaw betaChi Λ) i.val j.val k.val l.val) := by
  simp only [Chain.raw,Sector.labelSum_succ,Sector.labelSum_zero,Chain.flat_sum,zero_add,quad]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Sector.residual_one,StatisticalMechanics.PhaseDiagram.XY.Current.monomial_mul,
    StatisticalMechanics.PhaseDiagram.XY.Current.monomial_mul]
  simp only [StatisticalMechanics.PhaseDiagram.XY.Current.monomial_single,pow_one]
  rw [mul_comm _ (StatisticalMechanics.PhaseDiagram.XY.evaluation i),
    mul_comm _ (StatisticalMechanics.PhaseDiagram.XY.evaluation k),freeGraph_fourPoint]

theorem gap_eq (D : Finset ↥Λ) :
    quad (points D) (finite Λ) = 2 * shortage G (flat D) 1 := by
  rw [quad_points]
  simp only [finite,freeResponse,dite_eq_left (And.intro (Subtype.property _) (Subtype.property _))]
  rw [pairings,shortage,Chain.variance_flat,family,raw_four,mag]
  norm_num [Nat.factorial,Chain.row]
  ring

theorem finite_limit (hν : IsFreeBoundaryState betaChi ν) (o z x y : Site) :
    Tendsto (fun Λ => finite Λ o z x y) atTop (𝓝 (Bridge.deficit ν o z x y)) := by
  rw [StatisticalMechanics.free_unique hν free_at_chi]
  have he := tendsto_freeResponse betaChi_pos.le (Ω := id) (l := atTop)
    (fun S => eventually_ge_atTop S)
  exact ((he o x |>.mul (he z y)).add ((he o y).mul (he z x))).sub
    (tendsto_fourPoint betaChi_pos.le (Ω := id) (fun S => eventually_ge_atTop S) o z x y)

theorem quad_limit (hν : IsFreeBoundaryState betaChi ν) (D : Finset Site) :
    Tendsto (fun Λ => quad D (finite Λ)) atTop (𝓝 (quad D (Bridge.deficit ν))) :=
  tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
    tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => finite_limit hν ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin
end
