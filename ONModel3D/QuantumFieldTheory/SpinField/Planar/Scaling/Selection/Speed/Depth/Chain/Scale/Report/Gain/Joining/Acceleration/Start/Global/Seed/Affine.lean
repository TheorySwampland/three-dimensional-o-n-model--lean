module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Affine

/-! An affine identity in each cell is stable under the linear response, its finite sums, and convergent series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a θ : Wide} {B α : ℝ}
local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "L₀" => Kernel (Cell n) Unit M n
local notation "σ" => 1/(n:ℝ)
local notation "used" => (fun w : W => Finset.card (Activation.Label.seen (Prod.fst w)))

open Pressure.Grid.Local (Separate Depends)

variable {U V R : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {f g : (Cell n → U) → V}
namespace Affine

theorem const (v : V) : Separate (fun _ : Y → U => v) := by
  intro x i y r
  rw [sub_self,smul_zero,add_zero]

theorem map (P : V →ₗ[ℝ] R) (hf : Separate f) :
    Separate (fun x => P (f x)) := by
  intro x i y r
  dsimp only
  rw [hf,map_add,map_smul,map_sub]

theorem apply (P : V →L[ℝ] R) (hf : Separate f) :
    Separate (fun x => P (f x)) :=
  map P.toLinearMap hf

theorem add (hf : Separate f) (hg : Separate g) : Separate (fun x => f x + g x) := by
  intro x i y r
  dsimp only
  rw [hf,hg,add_sub_add_comm,smul_add,add_add_add_comm]

theorem sub (hf : Separate f) (hg : Separate g) : Separate (fun x => f x - g x) := by
  intro x i y r
  dsimp only
  rw [hf,hg,add_sub_add_comm,← smul_sub,sub_sub_sub_comm]

theorem smul (r : ℝ) (hf : Separate f) : Separate (fun x => r • f x) := by
  intro x i y c
  dsimp only
  rw [hf,smul_add,smul_comm r c,smul_sub]

theorem sum {ι : Type} (A : Finset ι) {h : ι → (Cell n → U) → V}
    (hh : ∀ i ∈ A, Separate (h i)) : Separate (fun x => ∑ i ∈ A, h i x) := by
  intro x i y r
  rw [← sum_sub_distrib,smul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j hj => hh j hj x i y r

theorem series {h : ℕ → (Cell n → U) → V} (hh : ∀ i, Separate (h i))
    (hs : ∀ x, HasSum (fun j => h j x) (f x)) : Separate f := by
  intro x i y r
  exact (hs _).unique (((hs x).add (((hs _).sub (hs x)).const_smul r)).congr_fun
    fun j => hh j x i y r)

theorem discount (r : ℝ) (hf : Separate f) :
    Separate (fun x => f (r • x)) := by
  intro x i v s
  have he : r • (Pi.single i v : Y → U) = Pi.single i (r • v) := by
    ext j
    by_cases hj : j = i
    · subst j; simp
    simp [Pi.single_eq_of_ne hj]
  dsimp only
  rw [smul_add,smul_comm r s,he,smul_add,he,hf]

end Affine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
