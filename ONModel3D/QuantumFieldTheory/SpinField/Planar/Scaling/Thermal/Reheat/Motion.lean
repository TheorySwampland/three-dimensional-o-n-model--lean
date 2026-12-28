module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Invariant
import NonzeroQFT.EuclideanCutoff

/-! Joint continuity of the heated two-point function under movement
of the field and of the displacement. The selected lattice diagonal
retains one prescribed moving point, in addition to all mixed moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Length (Band)
open QFTInfra.Foundation
open Stress (position)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite tendsto_latticePoint_translationSite)

variable {S : LatticeFamily} {P : FieldLaw 2} {Y : ℕ → FieldLaw 2}
  {η c C : ℝ}

theorem Growth.moving_kernel (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hS : IsRawField S) (hY : ∀ i, Y i ∈ family S) (hl : Tendsto Y atTop (𝓝 P))
    {x : ℕ → Point 2} {X : Point 2} (hX : X ≠ 0) (hx : ∀ i, x i ≠ 0)
    (ht : Tendsto x atTop (𝓝 X)) :
    Tendsto (fun i => kernel (Y i) (x i)) atTop (𝓝 (kernel P X)) := by
  change ∀ i, ∃ (b : ℕ → Band) (a z : ℕ → Spacing), Realization S b a z (Y i) at hY
  choose b a z hr using hY
  let W i j := law (XY.freeState (b i j)) S (fun _ => z i j) (a i j)
  obtain ⟨D, hD, hb⟩ := hg.bound hη hc S
  have hu (i) : ∀ᶠ j in atTop, Upper (W i j) D :=
    eventually_upper hS (hr i).field hD (hb _ _ _ _ (hr i))
  obtain ⟨good, hok, hd⟩ := Upper.diagonal hu (fun i => (hr i).field.1) hl
  let y i j := translationSite (a i j).val (x i)
  let v i j := (z i j).val ^ 2 * spinTwoPoint (XY.freeState (b i j)) (y i j)
  let ε (i : ℕ) := 1 / (i + 1 : ℝ)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (i : ℕ) : ∃ j, good i j ∧ (a i j).val ≤ ε i ∧
      dist (x i) (position (a i j) (y i j)) ≤ ε i ∧
      dist (v i j) (kernel (Y i) (x i)) ≤ ε i ∧
      (z i j).val ^ 2 ≤ D *
        (varianceUnit _ (Length.input (b i j)).positive.twoPoint_nonneg (a i j)).val ^ 2 := by
    have hε : 0 < ε i := by unfold ε; positivity
    have hy : Tendsto (fun j => position (a i j) (y i j)) atTop (𝓝 (x i)) :=
      tendsto_latticePoint_translationSite (a := fun j => (a i j).val)
        ⟨fun j => (a i j).property, (hr i).fine⟩ _
    have hbox := hb _ _ _ _ (hr i)
    have hv : Tendsto (v i) atTop (𝓝 (kernel (Y i) (x i))) :=
      (moving_limit hS (hr i).fine hD hbox (hr i).field (hx i) hy).1
    obtain ⟨j, h₁, h₂, h₃, h₄, _, h₅⟩ := ((hok i).and
      ((Tendsto.eventually_le_const hε (hr i).fine).and
        (((tendsto_iff_dist_tendsto_zero.mp hy).eventually_le_const hε).and
          (((tendsto_iff_dist_tendsto_zero.mp hv).eventually_le_const hε).and hbox)))).exists
    exact ⟨j, h₁, h₂, (dist_comm _ _).trans_le h₃, h₄, h₅⟩
  choose k hk ha hy hv hw using hs
  have hf : Vanishing (fun i => a i (k i)) :=
    squeeze_zero (fun i => (a i (k i)).property.le) ha he
  have hbox : BoxBound (fun i => XY.freeState (b i (k i))) (fun i => a i (k i))
      (fun i _ => z i (k i)) D :=
    Eventually.of_forall fun i => ⟨Length.input (b i (k i)), hw i⟩
  have hx' : Tendsto (fun i => position (a i (k i)) (y i (k i))) atTop (𝓝 X) :=
    ht.congr_dist (squeeze_zero (fun _ => dist_nonneg) hy he)
  have hm := (moving_limit hS hf hD hbox (hd k hk) hX (x := fun i => y i (k i)) hx').1
  exact hm.congr_dist (squeeze_zero (fun _ => dist_nonneg) hv he)

theorem Growth.moving_profile (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hS : IsRawField S) (hY : ∀ i, Y i ∈ family S) (hl : Tendsto Y atTop (𝓝 P))
    {x : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hx : ∀ i, 0 < x i)
    (ht : Tendsto x atTop (𝓝 r)) :
    Tendsto (fun i => profile (Y i) (x i)) atTop (𝓝 (profile P r)) := by
  have hne {s : ℝ} (hs : 0 < s) : (Pi.single 0 s : Point 2) ≠ 0 :=
    fun he => hs.ne' (by simpa using congrFun he 0)
  refine hg.moving_kernel hη hc hS hY hl (hne hr) (x := fun i => Pi.single 0 (x i))
    (fun i => hne (hx i)) ?_
  refine tendsto_pi_nhds.mpr fun j => ?_
  by_cases hj : j = 0
  · simpa only [hj, Pi.single_eq_same] using ht
  simp [hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
