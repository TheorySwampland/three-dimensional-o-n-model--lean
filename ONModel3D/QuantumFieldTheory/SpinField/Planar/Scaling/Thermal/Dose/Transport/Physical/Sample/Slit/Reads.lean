module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Replace

/-! A calibrated pair yields the two heated source vectors on
an intermediate slab. A reading entirely to the left of the near
slit tests the action of that slit on its incoming vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State heat rep value)
open Transfer (plane)
open Rank (Patch element)
open Positive.Opposite (reverse)
open FixedCenter.Large.Projection (lift inner_lift)
open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)
open Stiffness.Markov (upper lower reindex mirror)

variable {h : ℕ} {X Y : Observable}

open Selection.Threshold (Fiber)
open Cone (Realizes Acts Member)
open Positive.Cross (Frame)
open Positive.Cross.Ratio (frame step)
open Delete.Exterior (Motion System)
open Mixing (RegularHeat Advances)

variable {ι : Type} {l : Filter ι} {U : Ultrafilter ι}
    {P : Fiber} [CompleteSpace P.E] {F : Frame P l} {A : Frame P (U : Filter ι)}
    {G : Motion P} {J : ℕ} {b a t : ℝ} {N m : ι → ℕ}
    {v : ι → State} {x y o : P.E} {T : P.E →L[ℝ] P.E}

def level (N : ι → ℕ) (s : ℝ) (i : ι) := Thermal.Dose.Transport.Physical.Sample.Tilt.cut s (N i)

open Thermal.Dose.Transport.Physical.Sample.Tilt (endSite Between joint)
open Stress.Fixed (IsBoundedObservable)
open Wall.Separation.Patch.Density.Retreat (AtSite price)

variable {δ r s : ℝ} {R S : P.E →L[ℝ] P.E} {Y₀ : ι → Observable}

namespace Lift

variable (L : Lift (frame A G a) N a T)
    (K : Lift (frame A G a) N a R)
    (hs : System A G N J b) (hn : Tendsto N (U : Filter ι) atTop)
    (hh : RegularHeat P) (ha : 0 < a)
    (ho : Realizes (frame A G a) (fun _ => origin) o)

theorem after (s : ℝ) (i : ι) : DependsOn (L.late s i) (Stiffness.Markov.upper 2 (Thermal.Dose.Transport.Physical.Sample.Tilt.cut s (N i))) := by
  simpa only [add_zero,late] using time_upper (p := Thermal.Dose.Transport.Physical.Sample.Tilt.cut s (N i)) (L.upper i)

include hs hn hh ha ho

theorem left (ht : 0 < t) :
    Left A (level N t) L.early (step G t (G.L a (T o))) := by
  refine ⟨.of_forall L.early_nonneg,.of_forall fun i => ?_,?_⟩
  · refine (reverse_lower (L.upper i)).mono ?_
    intro z hz
    exact le_trans hz (Int.natCast_nonneg _)
  exact L.mirror_forecast hs hn hh ha ho ht (Delete.Exterior.radius_limit hn ht)

theorem right (ht : 0 < t) (hts : t < s) :
    Right A (level N t) (L.late s) (step G (s-t) (G.L a (T o))) := by
  have hm (i : ι) : ⌊t*N i⌋₊ ≤ ⌊s*N i⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hts.le (Nat.cast_nonneg _))
  refine ⟨.of_forall (L.late_nonneg s),.of_forall fun i => ?_,?_⟩
  · exact (L.after s i).mono fun _ hz => le_trans (Int.ofNat_le.mpr (hm i)) hz
  let m (i : ι) := ⌊s*N i⌋₊ - ⌊t*N i⌋₊
  have hg : Tendsto (fun i => (m i:ℝ)/N i) (U : Filter ι) (𝓝 (s-t)) := by
    refine ((Delete.Exterior.radius_limit hn (ht.trans hts)).sub
      (Delete.Exterior.radius_limit hn ht)).congr fun i => ?_
    rw [← sub_div,Nat.cast_sub (hm i)]
  have he (i : ι) : Slit.forecast (level N t i) (L.late s i) =
      project0 (atTime (m i) (L.sample i)) := by
    change project0 (atTime (-(⌊t*N i⌋₊:ℤ)) (atTime (⌊s*N i⌋₊:ℤ) (L.sample i))) = _
    rw [time_add]
    exact congrArg (fun q => project0 (atTime q (L.sample i))) (by have := hm i; unfold m; omega)
  simp only [he]
  exact L.forecast hs hn hh ha ho (sub_pos.mpr hts) hg

theorem score_limit (h₀ : 0 < s)
    (hx : ∀ᶠ i in U, DependsOn (Y₀ i) (Stiffness.Markov.lower 2 (-1)))
    (hu : Realizes A (fun i => project0 (Y₀ i)) x) :
    Tendsto (fun i => score (L.early i) (Y₀ i) (K.late s i))
      (U : Filter ι) (𝓝 ⟪T (G.L a⁻¹ x),G.L a⁻¹ (step G s (G.L a (R o)))⟫_ℝ) := by
  have hv : Realizes A (fun i => project0 (K.late s i)) (step G s (G.L a (R o))) :=
    K.forecast hs hn hh ha ho h₀ (Delete.Exterior.radius_limit hn h₀)
  have ht : ∀ᶠ i in U, DependsOn (K.late s i) (Stiffness.Markov.upper 2 0) :=
    .of_forall fun i => (K.after s i).mono fun _ hz => le_trans (Int.natCast_nonneg _) hz
  refine ((L.acts.forward _ _ (unscaled ha hu)).pair (unscaled ha hv)).congr' ?_
  filter_upwards [hx,ht,L.good] with i hi hj hk
  refine (Slit.sandwich (L.width i) hk.1 hk.2.1 hi hj).symm.trans ?_
  exact integral_congr_ae (.of_forall fun σ => congrArg (· * K.late s i σ)
    (mul_comm (Y₀ i σ) (L.early i σ)))

end Lift
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
