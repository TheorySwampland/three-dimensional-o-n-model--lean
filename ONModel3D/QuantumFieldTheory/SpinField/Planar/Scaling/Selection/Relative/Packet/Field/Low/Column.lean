module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Cubic

/-! Measure the invariant regular tests with any finite list of
energies. The common third weight works after centering and
averaging, including for a zero-energy coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (fixed action)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ} (a : Observation v d w)

open Stress.Insertion.Radial (Lowest)
open Orbit Orbit.Moment
open MeasureTheory

def column : v.U.Sym v.fixed →ₗ[ℝ] ℝ := a.read.comp (v.U.I v.fixed)

theorem reduced (hw : Lowest w) (x : v.U.Sym v.fixed) :
    a.column (v.U.reduced v.homogeneous v.estimates x) = factor m d • a.column x := by
  rw [column,LinearMap.comp_apply,LinearMap.comp_apply,v.U.reduced_apply,a.collect hw,
    smul_eq_mul]

theorem centered_size (x : regular v.fixed) :
    size v.fixed 3 2 (v.U.I v.fixed (v.U.C v.estimates x)).val ≤
      2 * size v.fixed 3 2 x.val := by
  refine hasSum_le ?_ (total v.fixed 3 2 le_rfl _) ((total v.fixed 3 2 le_rfl x).mul_left 2)
  intro n
  unfold price
  rw [v.U.lift,v.U.projection_slice,mul_left_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (weight_one ..))
  have h := v.U.lp_bound v.estimates (by norm_num : 1 ≤ ((2:ℕ):ENNReal))
    (by simp) (piece x n)
  have hp : (piece x n).val = (source v.fixed).slice cubes n x.val := rfl
  rw [v.U.lift,hp] at h
  exact h

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {p : ι → ℝ} {y : ι → space Q Δ} (b : ∀ i, Observation v (p i) (y i))

theorem many (x : regular v.fixed) :
    ‖LinearMap.pi (fun i => (b i).column) (v.U.C v.estimates x)‖ ≤
      ((∑ i, (b i).cost) * 2) * size v.fixed 3 2 x.val := by
  have h : 0 ≤ ∑ i, (b i).cost := Finset.sum_nonneg fun i _ => (b i).cost_nonneg
  rw [mul_assoc]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg h
    (mul_nonneg zero_le_two (size_nonneg ..)))).mpr fun i => ?_
  refine ((b i).read_bound _).trans (mul_le_mul ?_ (centered_size x) (size_nonneg ..) h)
  exact Finset.single_le_sum (f := fun j => (b j).cost)
    (fun j _ => (b j).cost_nonneg) (Finset.mem_univ i)

variable {q : κ → ℝ} {z : κ → space Q Δ} (c : ∀ i, Observation v (q i) (z i))

theorem jointly :
    Controlled (joint v.U v.estimates (LinearMap.pi fun i => (b i).column)
      (V := fun _ : κ => ℝ) (fun j => (c j).column)) := by
  let B := (∑ i, (b i).cost) * 2
  let C := (∑ j, (c j).cost) * 2
  refine ⟨3,2,le_rfl,max B C,le_max_of_le_left
    (mul_nonneg (Finset.sum_nonneg fun i _ => (b i).cost_nonneg) zero_le_two),fun x => ?_⟩
  rw [Prod.norm_def]
  exact max_le ((many b x).trans (mul_le_mul_of_nonneg_right (le_max_left B C)
    (size_nonneg ..))) ((many c x).trans (mul_le_mul_of_nonneg_right (le_max_right B C)
    (size_nonneg ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation
end
