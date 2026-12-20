module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Pair
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Cost
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Interior

/-! Bound the error of replacing the two internal sign laws by free
ones, keeping the actual square profile, os/vector/patch.md, lines 41–49. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude (read direction profile)
open AxialComparison (otherBlock)
open Sign (Assignment)
open scoped unitInterval

variable {D T Λ B A : Finset Site} {β : ℝ} {ρ : Site → ℝ}

open Amplitude (profile_in profile_out profile_nonneg abs_profile_le)
variable {l h : ℕ}

theorem direction_congr {V : Type} {t v : V → I} {b c b' c' : V → Bool} {i : V}
    (ht : t i = v i) (hb : b i = b' i) (hc : c i = c' i) :
    direction t b c i = direction v b' c' i := by
  apply Subtype.ext
  simp only [direction,AxialComparison.signedCoordinate,AxialComparison.radius,otherBlock,
    Function.comp_apply,ht,hb,hc]

theorem profile_restrict (g : A ⊆ D) (ρ c : Site → ℝ) (t : ↥D → I) :
    withExterior A (profile ρ c t) 0 = profile ρ 0 (read g t) := by
  funext x
  by_cases hx : x ∈ A
  · rw [withExterior, ite_eq_left hx, profile_in _ _ _ (g hx), profile_in _ _ _ hx]
    rfl
  · rw [withExterior, ite_eq_right hx, profile_out _ _ _ hx]
    rfl

theorem angular_free (g : A ⊆ D) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hb : ∀ x, ρ x ≤ 1)
    (t : ↥D → I) (hT : T ⊆ A) {F : C(↥A → Circle,ℝ)} (hF : UnitTest T F) :
    |angular β D ρ ρ 0 t (pull g F) - angular β A ρ 0 0 (read g t) F| ≤
      2 * ∑ x ∈ T, cost β A ρ x (read g t) := by
  have hz := abs_profile_le hρ hb (fun i => by rw [abs_of_nonneg (hρ i)]; exact hb _) t
  have hy := abs_profile_le (c := 0) hρ hb (fun _ => by simp) (otherBlock t)
  have hu := pair_free g hβ (fun i _ => profile_nonneg hρ hρ t i) hz
    (fun i _ => profile_nonneg hρ le_rfl (otherBlock t) i) hy hT
    (fun b c => F (direction (read g t) b c)) (fun i b c b' c' e =>
      hF.two i _ _ fun j hj => direction_congr rfl (e j hj).1 (e j hj).2)
  rw [profile_restrict g,profile_restrict g] at hu
  simp_rw [cost_eq g β ρ ρ 0 _ t]
  exact hu

namespace Cover

variable (C : Cover l h B)

theorem cost_le_local (g : C.region ⊆ D) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hb : ∀ x, ρ x ≤ 1)
    (t : ↥D → I) {x : Site} (hx : x ∈ C.K) :
    cost β C.region ρ x (read g t) ≤ cost β (cell h x) ρ x (read ((C.close hx).trans g) t) := by
  rw [cost_eq g β ρ 0 0, cost_eq _ β ρ 0 0]
  have he (u : ↥D → I) := C.local_plus hx hβ (fun i _ => profile_nonneg hρ le_rfl u i)
    (abs_profile_le hρ hb (fun _ => by simp) u)
  exact add_le_add (he t) (he (otherBlock t))

theorem angular_bound (g : C.region ⊆ D) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hb : ∀ x, ρ x ≤ 1)
    (t : ↥D → I) {F : C(↥C.region → Circle,ℝ)} (hF : UnitTest C.K F) :
    |angular β D ρ ρ 0 t (pull g F) - angular β C.region ρ 0 0 (read g t) F| ≤
      2 * ∑ x : ↥C.K, cost β (cell h x) ρ x (read ((C.close x.property).trans g) t) := by
  refine (angular_free g hβ hρ hb t C.kept hF).trans ?_
  rw [← Finset.sum_coe_sort C.K (fun x => cost β C.region ρ x (read g t))]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    C.cost_le_local g hβ hρ hb t x.property) (by norm_num)

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
