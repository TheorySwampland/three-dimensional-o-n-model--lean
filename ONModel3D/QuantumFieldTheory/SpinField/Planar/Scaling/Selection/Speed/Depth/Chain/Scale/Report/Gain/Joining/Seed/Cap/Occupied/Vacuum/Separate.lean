module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Mask

/-! Extend equality on the active atomic slots to arbitrary signed inputs. The inactive slots stay fixed throughout. -/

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

theorem by_active (A : Finset (Fin k)) {f g : (Fin k → M₀) → ℝ}
    (hf : ∀ Y i, i ∈ A → Tested fun z => f (update Y i z))
    (hg : ∀ Y i, i ∈ A → Tested fun z => g (update Y i z))
    (h : ∀ x : Fin k → Q₀, f (point θ ∘ x) = g (point θ ∘ x))
    (Y : Fin k → M₀) : f (mask θ A Y) = g (mask θ A Y) := by
  have he (B : Finset (Fin k)) (hb : B ⊆ A) (Z : Fin k → M₀)
      (hz : ∀ j ∉ B, ∃ x, Z j = point θ x) : f Z = g Z := by
    induction B using Finset.induction_on generalizing Z with
    | empty =>
      choose x hx using fun i => hz i (notMem_empty _)
      rw [funext hx]
      exact h x
    | @insert i B hi ih =>
      have ha := hb (mem_insert_self i B)
      have hw (w : Q₀) : f (update Z i (point θ w)) = g (update Z i (point θ w)) := by
        refine ih ((subset_insert _ _).trans hb) _ fun j hj => ?_
        by_cases hji : j = i
        · subst j
          exact ⟨w,update_self ..⟩
        rw [update_of_ne hji]
        exact hz j (by simp [hji,hj])
      simpa only [update_eq_self] using
        congrFun ((hf Z i ha).ext_point θ (hg Z i ha) hw) (Z i)
  exact he A (Subset.refl _) _ fun j hj => ⟨_,ite_eq_right hj⟩

theorem mask_update {A : Finset (Fin k)} {i : Fin k} (hi : i ∈ A)
    (Y : Fin k → M₀) (z : M₀) :
    mask θ A (update Y i z) = update (mask θ A Y) i z := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [mask,hi]
  simp [mask,update_of_ne hj]

theorem mask_fixed {A : Finset (Fin k)} {i : Fin k} (hi : i ∉ A)
    (Y : Fin k → M₀) (z : M₀) :
    mask θ A (update Y i z) = mask θ A Y := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [mask,hi]
  simp [mask,update_of_ne hj]

include ht in
theorem tested_slot {A : Finset (Fin k)} {i : Fin k} (hi : i ∈ A)
    (Y : Fin k → M₀) (T : Table.Map Graph) (hT : Symmetric M r T)
    (V : Space M r) :
    Tested fun z => Pressure.Convolution.read M r T hT (T₀ (mask θ A (update Y i z)) * V) := by
  obtain ⟨Q,hQ⟩ := ht (lift_tested M hs r T hT V)
  change ∀ y, Pressure.Convolution.read M r T hT (lift M hs r (D y) * V) = N.eval _ y Q at hQ
  simp only [mask_update hi,hQ]
  exact product_tested L θ hA hu _ i Q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
