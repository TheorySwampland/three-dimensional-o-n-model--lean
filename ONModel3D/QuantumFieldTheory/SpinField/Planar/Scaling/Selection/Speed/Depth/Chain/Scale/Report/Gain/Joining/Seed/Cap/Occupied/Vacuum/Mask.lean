module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Atom

/-! Place an actual point at every retained index and the exact unit at every other index. -/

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

def mask (θ : Wide) (A : Finset (Fin k)) (Y : Fin k → M₀) :=
  fun i => if i ∈ A then Y i else point θ (blank G u)

def cut (A : Finset (Fin k)) (x : Fin k → Q₀) :=
  fun i => if i ∈ A then x i else blank G u

theorem mask_point (A : Finset (Fin k)) (x : Fin k → Q₀) :
    mask θ A (point θ ∘ x) = fun i => point θ (cut A x i) := by
  funext i
  simp only [mask,cut,Function.comp_apply]
  split <;> rfl

theorem mask_mask {A B : Finset (Fin k)} (h : A ⊆ B) (Y : Fin k → M₀) :
    mask θ A (mask θ B Y) = mask θ A Y := by
  funext i
  by_cases hi : i ∈ A
  · simp [mask,hi,h hi]
  simp [mask,hi]

theorem mask_blank (Y : Fin k → M₀) :
    mask θ ∅ Y = (point θ ∘ fun _ : Fin k => blank G u) := by
  funext i
  simp [mask]

include hp in
theorem active_value (r : ℝ) (A : Finset (Fin k)) (x : Fin k → Q₀) :
    lift M hs r (D (P₀ (mask θ A (point θ ∘ x)))) =
      ∏ i ∈ A, atom M r c (L.families x i) := by
  rw [mask_point,L.product_point,hp,map_smul,lift_raw_eq]
  change atom M r c (stack (L.families (cut A x))) = _
  rw [atom_stack]
  refine (prod_subset (subset_univ A) (fun i _ hi => ?_)).symm.trans ?_
  · rw [Layout.families,cut,ite_eq_right hi]
    exact atom_unit rfl
  refine prod_congr rfl fun i hi => ?_
  rw [Layout.families,cut,ite_eq_left hi]
  rfl

include hp in
theorem empty_value (r : ℝ) (Y : Fin k → M₀) :
    lift M hs r (D (P₀ (mask θ ∅ Y))) = 1 := by
  have h := active_value L hA hu hs D hp r ∅ (fun _ => blank G u)
  rw [mask_blank,prod_empty] at h
  rw [mask_blank]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
