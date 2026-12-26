module

public import ONModel3D.StatisticalMechanics.Cylinder.Compression.Bound

/-! A vector estimate on the image of a smoothing operator suffices.
Only the rank of this image enters the trace bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compression

open Filter MeasureTheory
open Restriction (H)
open Smoothing (average)
open Rotor (orbital)
open scoped InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {ρ c B ε : ℝ}

theorem difference (hR : IsType R) (T A : Module.End ℂ (Carrier d)) (z : ℂ)
    (hε : 0 < ε) (hA : ∀ x, ‖A x‖ ≤ ‖x‖)
    (hT : ∀ x ∈ LinearMap.range A, ‖T x - z • x‖ ≤ ε * ‖x‖) (g : GroupO N) :
    ‖LinearMap.trace ℂ _ (T * A * R g) - z * LinearMap.trace ℂ _ (A * R g)‖ ≤
      ε * Module.finrank ℂ (LinearMap.range A) := by
  have he (x) (hx : x ∈ LinearMap.range A) :
      ‖(T - z • (1 : Module.End ℂ (Carrier d))) x‖ ≤ ε * ‖x‖ := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact hT x hx
  have ht := ranked (T - z • 1) A (R g) hε hA (fun x => (hR.2.2 g x).le) he
  rw [sub_mul, smul_mul_assoc, one_mul, sub_mul, smul_mul_assoc, map_sub, map_smul,
    smul_eq_mul] at ht
  exact ht

theorem local_limit (N : ℕ+) (n M : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (d : ℕ+) (R : Action N d) (hR : IsType R),
      Module.finrank ℂ (LinearMap.range (average (Smoothing.kernel N n) R)) ≤ M ∧
      ∀ x ∈ LinearMap.range (average (Smoothing.kernel N n) R), Rotor.Stable hR C x)
    (hρ : 0 < ρ) (hr : 0 < r) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in atTop, ∀ (d : ℕ+) (R : Action N d), IsType R →
      DegreeLE R (B * Real.sqrt L.val) → ∀ c : ℝ, HasCasimir R c → ∀ g : GroupO N,
        ‖LinearMap.trace ℂ _ (orbital L r ρ R * average (Smoothing.kernel N n) R * R g) -
          (Real.exp (-(r:ℝ) * shift ρ c L) : ℂ) *
            LinearMap.trace ℂ _ (average (Smoothing.kernel N n) R * R g)‖ ≤ ε := by
  let δ := ε / ((M:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [Rotor.limit N hρ hr hB hC hδ] with L hL d R hR hD c hc g
  obtain ⟨hm, hx⟩ := h d R hR
  refine (difference hR _ _ _ hδ (contraction hR n) (fun x hax => ?_) g).trans ?_
  · rw [Rotor.orbital_apply hR, Complex.coe_smul]
    exact hL d R hR hD c hc x (hx _ hax)
  have hdim := (Nat.cast_le (α := ℝ)).mpr hm
  exact (mul_le_mul_of_nonneg_left (hdim.trans (le_add_of_nonneg_right zero_le_one))
    hδ.le).trans_eq (div_mul_cancel₀ _ (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compression
end
