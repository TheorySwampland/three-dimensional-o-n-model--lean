module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Switch

/-! # Moving between arbitrary finite records by a fixed family of spin rotations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open CenterPlane
open Stiffness.Markov (level lower upper given mirror reindex)

variable {s t u : Finset Bit} {ν : ProbabilityMeasure (SpinConfiguration 2)}

def Sends (x y : Row s) : Prop :=
  ∃ g : Site → Rot 2, ∀ {t : Finset Bit}, Disjoint s t → ∀ z : Row t, ∀ σ : Config,
    turn (area s) g σ ∈ hit y ∩ hit z ↔ σ ∈ hit x ∩ hit z

namespace Sends

variable {x y w : Row s}

theorem refl (x : Row s) : Sends x x := by
  refine ⟨fun _ => LinearIsometryEquiv.refl ℝ _,fun _ _ σ => ?_⟩
  have he : turn (area s) (fun _ => LinearIsometryEquiv.refl ℝ _) σ = σ := by
    funext p
    unfold turn
    split <;> rfl
  rw [he]

theorem trans (h₁ : Sends x y) (h₂ : Sends y w) : Sends x w := by
  obtain ⟨g,hg⟩ := h₁
  obtain ⟨f,hf⟩ := h₂
  refine ⟨fun i => (g i).trans (f i),fun {t} ht z σ => ?_⟩
  have he : turn (area s) (fun i => (g i).trans (f i)) σ =
      turn (area s) f (turn (area s) g σ) := by
    funext p
    by_cases hp : p ∈ area s
    · simp only [turn,ite_eq_left hp]
      rfl
    simp only [turn,ite_eq_right hp]
  rw [he,hf ht,hg ht]

theorem one_way (i : ↥s) (hi : y i = !(x i))
    (hxy : ∀ j, j ≠ i → x j = y j)
    (ht : Disjoint s t) (z : Row t) (σ : Config) (hσ : σ ∈ hit x ∩ hit z) :
    turn (area s) (BitTurn.rotate i (x i)) σ ∈ hit y ∩ hit z := by
  have hx := hit_iff.mp hσ.1
  refine ⟨hit_iff.mpr fun j => ?_,hit_iff.mpr fun j => ?_⟩
  · rw [BitTurn.effect i (x i) σ (hx i)]
    by_cases hj : j = i
    · subst j
      exact (ite_eq_left rfl).trans hi.symm
    rw [ite_eq_right (show j.val ≠ i.val from fun h => hj (Subtype.ext h)),hx j,hxy j hj]
  rw [BitTurn.effect i (x i) σ (hx i)]
  rw [ite_eq_right (show j.val ≠ i.val from fun h =>
    Finset.disjoint_left.mp ht i.property (h ▸ j.property))]
  exact hit_iff.mp hσ.2 j

theorem one (i : ↥s) (hi : y i = !(x i)) (hxy : ∀ j, j ≠ i → x j = y j) : Sends x y := by
  refine ⟨BitTurn.rotate i (x i),fun {t} ht z σ => ⟨fun hσ => ?_,one_way i hi hxy ht z σ⟩⟩
  have he := one_way i (show x i = !(y i) by simp [hi])
    (fun j hj => (hxy j hj).symm) ht z _ hσ
  rw [hi,BitTurn.cancel] at he
  exact he

theorem all (x y : Row s) : Sends x y := by
  classical
  suffices h : ∀ A : Finset ↥s, ∀ v : Row s, (∀ i ∉ A, v i = y i) → Sends v y from
    h Finset.univ x fun i hi => False.elim (hi (Finset.mem_univ i))
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro v hv
    rw [show v = y from funext fun i => hv i (Finset.notMem_empty i)]
    exact refl y
  | @insert i A _ ih =>
    intro v hv
    let w := Function.update v i (y i)
    have h₁ : Sends w y := ih w fun j hj => by
      by_cases hi : j = i
      · subst j; simp [w]
      simpa only [w,Function.update_of_ne hi] using hv j
        (by simp only [Finset.mem_insert,not_or]; exact ⟨hi,hj⟩)
    by_cases he : v i = y i
    · rwa [show w = v by simp [w,← he]] at h₁
    have hh : y i = !(v i) := by cases hx : v i <;> cases hy : y i <;> simp_all
    exact trans (one i (x := v) (y := w) (by simpa [w] using hh)
      (fun j hj => (Function.update_of_ne hj ..).symm)) h₁

end Sends

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
