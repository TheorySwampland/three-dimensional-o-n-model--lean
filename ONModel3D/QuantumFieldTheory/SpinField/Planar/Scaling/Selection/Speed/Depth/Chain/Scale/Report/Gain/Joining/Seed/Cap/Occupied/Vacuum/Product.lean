module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Separate

/-! Multiplication on disjoint sets is exact for the two copies of the actual signed input. Neither copy is averaged over a new spin or spatial orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset Network Network.Flow Spherical
open Spherical.Projection.Registration (Model vacuum)
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Place (blank)
open Letter.Period.Magnetic.Placement (Layout stack place)
open Slot (Mass Local point)
open scoped Classical

variable {κ : Type} {F G : Frame κ}
    {u b s r c : ℝ} {θ : Wide} {k : ℕ} {M : Model F}

local notation "north₀" => Graph.single Atlas.north Atlas.north_norm
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable (L : Layout G u b k) (hA : 1 ≤ G.protect) (hu : u < 1/2)
    (hs : 0 < s) (D : Mass G b →L[ℝ] N Graph)
    (hp : ∀ x : Local G b, D (point θ x) = c ^ count x.val.2 • M.raw s (north₀ x.val))
    (ht : ∀ {f : N Graph → ℝ}, Tested f → Tested (f ∘ D))

local notation "M₀" => Mass G u
local notation "Q₀" => Local G u
local notation "B₀" => point θ (blank G u)
local notation "P₀" => L.product θ hA hu
local notation "T₀" => fun Y => lift M hs r (D (P₀ Y))

open Function

theorem reading_ext {x y : Space M r}
    (h : ∀ (T : Table.Map Graph) (hT : Pressure.Convolution.Symmetric M r T),
      Pressure.Convolution.read M r T hT x = Pressure.Convolution.read M r T hT y) : x = y := by
  obtain ⟨x,rfl⟩ := Pressure.Convolution.surjective M r x
  obtain ⟨y,rfl⟩ := Pressure.Convolution.surjective M r y
  exact (project_eq M r).mpr h

include hp ht in
theorem masked_product (r : ℝ) {A B : Finset (Fin k)} (h : Disjoint A B) (Y : Fin k → M₀) :
    lift M hs r (D (P₀ (mask θ (A ∪ B) Y))) =
      lift M hs r (D (P₀ (mask θ A Y))) * lift M hs r (D (P₀ (mask θ B Y))) := by
  let V := fun S Z => lift M hs r (D (P₀ (mask θ S Z)))
  refine reading_ext fun T hT => ?_
  let R := Pressure.Convolution.read M r T hT
  have ha := by_active (θ := θ) (A ∪ B) (f := fun Z => R (V (A ∪ B) Z))
    (g := fun Z => R (V A Z * V B Z)) (by
      intro Z i hi
      simpa only [mul_one] using tested_slot L hA hu hs D ht hi Z T hT 1) (by
      intro Z i hi
      rcases mem_union.mp hi with hi|hi
      · have hu' := disjoint_left.mp h hi
        dsimp only [V]
        simp only [mask_fixed hu']
        exact tested_slot L hA hu hs D ht hi Z T hT (V B Z)
      have hu' := disjoint_left.mp h.symm hi
      dsimp only [V]
      simp only [mask_fixed hu']
      simp_rw [mul_comm (lift M hs r (D (P₀ (mask θ A Z))))]
      exact tested_slot L hA hu hs D ht hi Z T hT (V A Z)) (by
      intro x
      dsimp only [V]
      rw [active_value L hA hu hs D hp,active_value L hA hu hs D hp,
        active_value L hA hu hs D hp,prod_union h]) Y
  simpa only [V,mask_mask (Subset.refl (A ∪ B)),mask_mask (show A ⊆ A ∪ B from subset_union_left),
    mask_mask (show B ⊆ A ∪ B from subset_union_right)] using ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
