module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Square
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Square
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Wall

/-! A lower pair, possibly signed, and its mirror. The same
first-prediction price is used at each of the four centers. The
axis and the integer level may vary with the lattice spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Construction Stress.Fixed.Construction.Transfer
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi betaChi_pos)
open Stiffness.Markov (level lower mirror reindex)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open PhaseDiagram.XY (freeState)

theorem lower_mirror {X : Reading} {q : Fin 3} {k : ℤ} (hX : IsBoundedObservable X)
    (hs : DependsOn X (lower q k)) :
    (∫ σ, predictOld (level q k) X σ ^ 2 ∂vacuum) =
      reflect (Normal.axis q) (freeState betaChi).toMeasure (2*k) X X := by
  have he := Stiffness.Markov.integral_mirror_sq betaChi_pos Detection.Positive.Transfer.phase
    (Detection.Mixing.bounded_square hX)
    (CenterPlane.measurable_observed hX.1 hs).stronglyMeasurable
  refine (integral_congr_ae ((predicted hX _).symm.mono fun _ hu =>
    congrArg (· ^ 2) hu)).trans (he.symm.trans ?_)
  unfold reflect
  rw [Normal.axis_mirror]
  exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)

variable {ι : Type*} {l : Filter ι} {q : ι → Fin 3} {k : ι → ℤ}
    {Z : ι → Reading} {r : ι → ℕ} {B : ℝ}

/-- The origin and the axis need not agree with those of either
insertion. Neither insertion requires a sign condition. -/
theorem signed_second (ht : Current.BoundedTwist) (hr : Tendsto r l atTop) (hb : 0 < B)
    (hs : ∀ᶠ i in l, ∃ (x : Fin 2 → Site) (Y : Fin 2 → Reading),
      16 * (r i:ℝ) < dist (x 0) (x 1) ∧
      (∀ j, x j (q i) + 32 * r i ≤ k i) ∧ Z i = group Y x Finset.univ ∧
      ∀ j, IsBoundedObservable (Y j) ∧ DependsOn (Y j) (box (r i) : Set Site) ∧
        prediction (Y j) (r i) ≤ B) :
    ∃ M > (0:ℝ), ∀ᶠ i in l,
      Integrable (fun σ => predictOld (level (q i) (k i)) (Z i) σ ^ 2) vacuum ∧
      (∫ σ, predictOld (level (q i) (k i)) (Z i) σ ^ 2 ∂vacuum) ≤ M := by
  let S := (Finset.univ : Finset (Fin 2))
  let N := Fintype.card (S ⊕ S)
  obtain ⟨C,hc,hw⟩ := wall_of_twist free_at_chi ht N
  refine ⟨C * ∏ _i : Fin N, B,mul_pos hc (Finset.prod_pos fun _ _ => hb),?_⟩
  filter_upwards [hr.eventually hw,hr.eventually (eventually_gt_atTop 0),hs]
    with i hw' hi hs'
  obtain ⟨x,Y,hd,hl,he,hy⟩ := hs'
  have hY := fun j => (hy j).1
  have hD := fun j => (hy j).2.1
  have hB := fun j => (hy j).2.2
  have hX := group_bounded hY x S
  have hm := group_local (freeState betaChi) hY hD x S
  have hh : DependsOn (group Y x S) (lower (q i) (k i)) := by
    apply hm.dependsOn.mono
    intro w hw
    obtain ⟨j,_,u,hu,rfl⟩ := Set.mem_iUnion₂.mp hw
    change x j (q i) + u (q i) ≤ k i
    have ht := ((PhaseDiagram.Pressure.box_mem_iff _ _).mp hu (q i)).2
    have := hl j
    omega
  have hap : Apart x (r i) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact hd
    · rw [dist_comm]
      exact hd
    exact (hab rfl).elim
  let n := Normal.axis (q i)
  have hgap : ∀ j, n.ht (x j) + 32 * r i ≤ 2 * k i := by
    intro j
    rw [show n = Normal.axis (q i) from rfl,Normal.axis_ht]
    have := hl j
    omega
  have hp := apart hi hap hgap
  rw [he]
  refine ⟨predicted_square hX _,?_⟩
  rw [lower_mirror hX hh,reflect_group]
  let e := (Fintype.equivFin (S ⊕ S)).symm
  have he' := doubled_estimate (E := fun _ => B) hY hD hB n S
  have hu' := (hw' _ hp).estimate (X := pack (doubledReading n Y S)) free_at_chi hi hp
    (fun j => (he' (e j)).1) (fun j => (he' (e j)).2.1)
  refine (le_abs_self _).trans (hu'.trans (mul_le_mul_of_nonneg_left ?_ hc.le))
  refine Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg ..) fun j _ => ?_
  refine (he' (e j)).2.2.trans ?_
  cases e j <;> exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
