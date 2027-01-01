module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Recenter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! Apply the regularized annular series to the unique center of a contact socket. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (F : Network.Flow.Frame κ) (b : Book κ) (L H : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (t : Sphere → Template (Space J) J κ)
    (y : Point 2) (g : Sphere)
local notation "E" => Space J
local notation "R₀" => Branch (Space J) Sphere

open Insertion.Tree.Route (sample physical)
open Insertion.Tree (evaluates forest)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Network.Flow.Room
variable (D₁ : Matrix κ κ J) {w O v : Family} {F g} (hf : Fit F)

open Joint.Density.Annulus (Total total remote outer far near)
open Letter.Period.Magnetic.Short (locations)
open Network.Flow.Mark (Interior moment)
open Module
variable (K : Point 2 → Space J →ₗ[J] J)
    (K₀ : Family → Point 2 → J)
    (hk : ∀ {O : Family}, Interior O → ∀ y, (∀ i, locations O i ≠ y) → K y (word J O) = K₀ O y)
    (ht : ∀ {O : Family}, Interior O → ∀ {x : Point 2} {a b : ℝ},
      (∀ y, a ≤ radius (y-x) → radius (y-x) ≤ b → ∀ i, locations O i ≠ y) →
      Total (band x a b) (K₀ O) (total (band x a b) (K₀ O)))
    {N : Tuning κ} {n : ℕ}
local notation "B₀" => F.ratio.val
local notation "I" => field b L D D₁ K F
local notation "C₀" => Joint.Density.Annulus.close
local notation "T₀" => Joint.Density.Annulus.plain

omit [Fintype κ] in
theorem pit_pos (F : Network.Flow.Frame κ) (N : Tuning κ) (g : Sphere) :
    0 < F.pit N g := mul_pos (F.finer _).property g.2.property

omit [Fintype κ] in
theorem pit_le (F : Network.Flow.Frame κ) (N : Tuning κ) (g : Sphere) :
    F.pit N g ≤ g.2.val := mul_le_of_le_one_left g.2.property.le (F.finer_le _)

include hf hk ht

theorem close_total (N : Tuning κ) (h : ClearAt F O g) (hp : Plain O) (c : Fin 2) (n : ℕ) :
    Total (C₀ F N (O,g,c) n) (I (T₀ (O,g,c))) (total (C₀ F N (O,g,c) n) (K₀ (T₀ (O,g,c)))) := by
  obtain ⟨ho,i,hi,hg⟩ := rooted_positions hf h hp c
  rw [pit_band]
  refine field_band b L D D₁ K K₀ hk ht ho ?_
  intro y hy hy' j hj
  by_cases he : i = j
  · subst j
    rw [← hj,hi,sub_self,Mobius.Table.radius_zero] at hy
    exact (mul_pos (pit_pos F N g) (inv_pos.mpr (pow_pos F.ratio.property _))).not_ge hy
  rw [← hj] at hy'
  exact (hg j he).not_ge (hy'.trans ((mul_le_of_le_one_right (pit_pos F N g).le
    (inv_le_one_of_one_le₀ (one_le_pow₀ F.ratio_ge))).trans (pit_le F N g)))

theorem inner_sum (N : Tuning κ) (h : ClearAt F O g) (hp : Plain O) (c : Fin 2)
    (e m : J) (μ : Dual ℝ J)
    (hs : ∀ {v : Family}, Interior v → ∀ {R₁ : ℝ}, 0 < R₁ → ∀ i,
      (∀ j, i ≠ j → R₁ < radius (locations v j - locations v i)) →
      ∀ μ₀ : Dual ℝ J, Summable fun j => μ₀
        (total (band (locations v i) (shrinking R₁ B₀ (j+1))
          (shrinking R₁ B₀ j)) (K₀ v) - m * moment L v)) :
    Summable fun j => μ (Joint.Density.Annulus.near F N (moment L) I e m (O,g,c) j) := by
  obtain ⟨ho,i,hi,hg⟩ := rooted_positions hf h hp c
  have hw := hs ho (pit_pos F N g) i
    (fun j hj => by rw [hi]; exact (pit_le F N g).trans_lt (hg j hj))
    (μ.comp (LinearMap.mulLeft ℝ e))
  rw [hi] at hw
  refine hw.congr fun j => ?_
  rw [Joint.Density.Annulus.near,(close_total b L D D₁ hf K K₀ hk ht N h hp c j).eq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
