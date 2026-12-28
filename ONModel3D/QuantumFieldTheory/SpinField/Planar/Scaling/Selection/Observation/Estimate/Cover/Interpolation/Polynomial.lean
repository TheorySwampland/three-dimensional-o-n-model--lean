module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Graded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform fourth-order estimates for the actual local cubics and
for adjacent differences expressed in the same coordinate frame.
The radius six permits three successive single-axis translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open Ward.Cubic (lift)

variable {a : Spacing} {z : Site} {p : Point 2} {h B c : ℝ}
    {b : Fin 3 → ℝ} {A : Fin 3 → Fin 3 → ℝ} {D : Fin 3 → Fin 3 → Fin 3 → ℝ}

theorem graded_cubic (hh : 0 ≤ h) (hu : h ≤ 1) (hB : 0 ≤ B)
    (hc : |c| ≤ B*h^4) (hb : ∀ i, |b i| ≤ B*h^3)
    (hA : ∀ i j, |A i j| ≤ B*h^2) (hD : ∀ i j k, |D i j k| ≤ B*h)
    (hp : ‖p-point a z‖ ≤ 6*h) :
    Graded p h (289*(289*(289*B))) 4 (P a z c b A D) := by
  let o := point a z
  let T (i j k : Fin 3) (_ : Point 2) := D i j k
  let S (i j : Fin 3) := lift o (A i j) (T i j)
  let R (i : Fin 3) := lift o (b i) (S i)
  have ht (i j k) : Graded p h B 1 (T i j k) :=
    Graded.constant p hh hu hB (by rw [pow_one]; exact hD i j k)
  have hs (i j) : Graded p h (289*B) 2 (S i j) :=
    Graded.layer hh hu hB hp (hA i j) (ht i j)
  have hr (i) : Graded p h (289*(289*B)) 3 (R i) :=
    Graded.layer hh hu (by positivity : 0 ≤ 289*B) hp
      ((hb i).trans (mul_le_mul_of_nonneg_right (by linarith only [hB]) (by positivity))) (hs i)
  exact Graded.layer hh hu (by positivity : 0 ≤ 289*(289*B)) hp
    (hc.trans (mul_le_mul_of_nonneg_right (by linarith only [hB]) (by positivity))) hr

theorem scaled :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Spacing} {z : Site} {B c : ℝ} {b : Fin 3 → ℝ}
      {A : Fin 3 → Fin 3 → ℝ} {D : Fin 3 → Fin 3 → Fin 3 → ℝ} {p : Point 2},
      a.val ≤ 1 → 0 ≤ B → |c| ≤ B*a.val^4 → (∀ i, |b i| ≤ B*a.val^3) →
      (∀ i j, |A i j| ≤ B*a.val^2) → (∀ i j k, |D i j k| ≤ B*a.val) →
      ‖p-point a z‖ ≤ 6*a.val → ∀ k ≤ 4,
        ‖iteratedFDeriv ℝ k (P a z c b A D) p‖ ≤ C*B*a.val^(4-k) := by
  refine ⟨289^3,by norm_num,?_⟩
  intro a z B c b A D p ha hB hc hb hA hD hp k hk
  exact ((graded_cubic a.property.le ha hB hc hb hA hD hp).bound k hk).trans_eq (by ring)

theorem polynomial :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Spacing} {z : Site} {B c : ℝ} {b : Fin 3 → ℝ}
      {A : Fin 3 → Fin 3 → ℝ} {D : Fin 3 → Fin 3 → Fin 3 → ℝ} {p : Point 2},
      a.val ≤ 1 → 0 ≤ B → |c| ≤ B → (∀ i, |b i| ≤ B) →
      (∀ i j, |A i j| ≤ B) → (∀ i j k, |D i j k| ≤ B) →
      ‖p-point a z‖ ≤ 6*a.val → ∀ k ≤ 4,
        ‖iteratedFDeriv ℝ k (P a z c b A D) p‖ ≤ C*B := by
  refine ⟨289^3,by norm_num,?_⟩
  intro a z B c b A D p ha hB hc hb hA hD hp k hk
  have he := graded_cubic (a := a) (z := z) (p := p)
    (c := c) (b := b) (A := A) (D := D) zero_le_one le_rfl hB
    (by simpa using hc) (by simpa using hb) (by simpa using hA) (by simpa using hD)
    (by linarith only [hp,ha])
  exact (he.bound k hk).trans_eq (by rw [one_pow]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
