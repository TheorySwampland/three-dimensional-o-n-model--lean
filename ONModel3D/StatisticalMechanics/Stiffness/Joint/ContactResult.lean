module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactCurrent

/-! Two currents, the first of them tested by a curl, factorize from every product of
fields with supports away from the curl. The second current may meet both the curl
and the other fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System

open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.Critical (RealTest)

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} (S : System 𝒜 κ c m) {n : ℕ}

theorem current_contact {h u : Fin 3 → RealTest} (hh : Compact h) (hu : Compact u)
    {v : Fin n → Test} (hv : ∀ i, Compact (v i))
    (hd : ∀ i a j, Disjoint (tsupport (⇑(h j))) (tsupport (⇑(v i a)))) :
    S.mean (S.field (cur (curl h)) * S.field (cur u) * ∏ i, S.field (v i)) =
      κ * dot (curl h) u * S.mean (∏ i, S.field (v i)) := by
  classical
  let F (w : 𝒜) : ℝ := S.mean (S.field (cur (curl h)) * S.field (cur u) * w) -
    κ * dot (curl h) u * S.mean w
  suffices hz : F (∏ i, S.field (v i)) = 0 from sub_eq_zero.mp hz
  have hF (w : 𝒜) : F w = ∑ i, ∑ j, S.currentForm w i j (h i) (u j) := by
    have h1 : S.field (cur (curl h)) = ∑ i, S.field (cur (curl (Pi.single i (h i)))) := by
      rw [cur_curl_eq_sum, map_sum]
      rfl
    have h2 : S.field (cur u) = ∑ j, S.field (cur (Pi.single j (u j))) := by
      rw [← map_sum, ← map_sum, Finset.univ_sum_single]
    have h3 : dot (curl h) u =
        ∑ i, ∑ j, dot (curl (Pi.single i (h i))) (Pi.single j (u j)) := by
      have h4 : curl h = ∑ i, curl (Pi.single i (h i)) := by
        have h5 := map_sum curlLinear (fun i => (Pi.single i (h i) : Fin 3 → RealTest)) Finset.univ
        rwa [Finset.univ_sum_single] at h5
      rw [h4]
      conv_lhs => rw [← Finset.univ_sum_single u]
      simp only [← dotForm_apply, map_sum, LinearMap.sum_apply]
      exact Finset.sum_comm
    simp only [currentForm_apply, F, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2, h3, Finset.sum_mul_sum, Finset.sum_mul, map_sum]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => ?_) (by ring)
    rw [Finset.sum_mul, map_sum]
  have h2 (i : Fin n) : S.field (v i) = ∑ a, S.field (Pi.single a (v i a)) := by
    rw [← map_sum, Finset.univ_sum_single]
  have hs (s : Finset (Fin n → Option (Fin 3))) (w : (Fin n → Option (Fin 3)) → 𝒜) :
      F (∑ a ∈ s, w a) = ∑ a ∈ s, F (w a) := by
    simp only [F, Finset.mul_sum, map_sum, Finset.sum_sub_distrib]
  rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_univ_sum, hs]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [hF]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    S.currentForm_slots i j a (hh i) (hu j) (fun l => hv l (a l)) fun l => hd l (a l) i

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.System
end
