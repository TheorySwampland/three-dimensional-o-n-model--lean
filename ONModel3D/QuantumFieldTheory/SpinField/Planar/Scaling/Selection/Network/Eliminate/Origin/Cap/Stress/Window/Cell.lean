module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim.Local

/-! A compact magnetic word tested against a bounded lattice observable
is the integral of a step function on the product of the spatial cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured axialUnit)
open Planar.Stress.Fixed (Observable)
open Planar.Stress (position)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R A K : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Planar.Stress.Multiple.Expansion.Window (Block)
open Planar.Stress.Fixed (IsBoundedObservable)
open Planar.Stress.Fixed.Construction (finite_position_support)
open Planar.Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open Collision (cell)

def weight (b : Block) (x : Config 2 b.n) : ℝ := ∏ j, b.f j (x j)

def grid (hν : IsFreeBoundaryState betaChi ν) (b : Block) (a : Spacing)
    (Y : Observable) (z : Fin b.n → Site) : ℝ :=
  weight b (position a ∘ z) * wordAt hν a Y b.l z

theorem grid_support (hν : IsFreeBoundaryState betaChi ν) {b : Block} (hb : b.compact)
    (a : Spacing) (Y : Observable) (z : Fin b.n → Site) (hz : z ∉ places a hb) :
    grid hν b a Y z = 0 := by
  classical
  have hn : ¬ ∀ j, b.f j (position a (z j)) ≠ 0 := fun h =>
    hz (Fintype.mem_piFinset.mpr fun j =>
      (finite_position_support a (hb j)).mem_toFinset.mpr (h j))
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  rw [grid,weight, Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_mul]

theorem block_sum (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F)
    {b : Block} (hb : b.compact) (a : Spacing) (σ : SpinConfiguration 2) :
    Point.Trim.sample F (axialUnit hν) a b σ =
      (a.val ^ 3) ^ b.n * ∑ z ∈ places a hb,
        weight b (position a ∘ z) * spinWord (axialUnit hν) a b.l z σ := by
  classical
  let v (j : Fin b.n) (y : Site) :=
    b.f j (position a y) * ((axialUnit hν a).val * (σ y).val (b.l j))
  have he (j : Fin b.n) :
      field F (axialUnit hν) a (b.l j) σ (b.f j) =
        a.val ^ 3 * ∑ y ∈ (finite_position_support a (hb j)).toFinset, v j y := by
    rw [field_sum hS, Finset.mul_sum]
    refine tsum_eq_sum fun y hy => ?_
    have h : b.f j (position a y) = 0 :=
      Classical.byContradiction fun hn => hy ((finite_position_support a (hb j)).mem_toFinset.mpr hn)
    rw [h,zero_mul,mul_zero]
  change (∏ j, field F (axialUnit hν) a (b.l j) σ (b.f j)) = _
  simp only [he, Finset.prod_mul_distrib, Fin.prod_const, Finset.prod_univ_sum, v,
    places, weight, spinWord, Function.comp_apply]

theorem block_integral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F)
    {b : Block} (hb : b.compact) (a : Spacing) {Y : Observable} (hY : IsBoundedObservable Y) :
    (∫ σ, Y σ * Point.Trim.sample F (axialUnit hν) a b σ ∂ν.toMeasure) =
      ∫ x : Config 2 b.n, grid hν b a Y (cell a ∘ x) := by
  classical
  rw [Current.Lattice.Contact.integral_cells a _ (grid_support hν hb a Y)]
  have he (σ : SpinConfiguration 2) :
      Y σ * Point.Trim.sample F (axialUnit hν) a b σ =
        (a.val ^ 3) ^ b.n * ∑ z ∈ places a hb,
          weight b (position a ∘ z) * (Y σ * spinWord (axialUnit hν) a b.l z σ) := by
    rw [block_sum hν hS hb, mul_left_comm, Finset.mul_sum]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm ..)
  simp only [he, integral_const_mul]
  rw [integral_finsetSum _ fun z _ =>
    ((hY.mul (spinWord_bounded (axialUnit hν) a b.l z)).integrable ν).const_mul _]
  simp only [integral_const_mul, grid, wordAt, spinWord]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
