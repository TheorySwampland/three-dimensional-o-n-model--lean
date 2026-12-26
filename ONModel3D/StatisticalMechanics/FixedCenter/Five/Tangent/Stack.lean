module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Copy
import Mathlib.Tactic

/-! Sum the tangent planes over replicas, using the raised comparison only
at the distinguished copy. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open Coordinate Linear

variable {V E κ : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype κ]
    {u v : E → V} {J : E → ℝ} {D b : ℝ} {d : V → ℝ}

def baseLine (u v : E → V) (J : E → ℝ) (b : ℝ) (d : V → ℝ) (σ : κ → ℝ)
    (A : κ → V → ℝ) (z p : κ × V → ℝ) : ℝ :=
  ∑ c, copyLine u v J b d (σ c) (A c) (replica z c) (replica p c)

def baseError (D b : ℝ) (d : V → ℝ) (σ : κ → ℝ)
    (A : κ → V → ℝ) (z p : κ × V → ℝ) : ℝ :=
  ∑ c, copyError D b d (σ c) (A c) (replica z c) (replica p c)

theorem baseLine_smul (u v : E → V) (J : E → ℝ) (b : ℝ) (d : V → ℝ)
    (σ : κ → ℝ) (A : κ → V → ℝ) (z p : κ × V → ℝ) (r : ℝ) :
    baseLine u v J b d σ A z (r • p) = r * baseLine u v J b d σ A z p := by
  rw [baseLine, baseLine, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => copyLine_smul _ _ _ _ _ _ _ _ (replica p c) r

omit [DecidableEq V] in
theorem baseError_smul (D b : ℝ) (d : V → ℝ) (σ : κ → ℝ) (A : κ → V → ℝ)
    (z p : κ × V → ℝ) (r : ℝ) :
    baseError D b d σ A z (r • p) = r ^ 2 * baseError D b d σ A z p := by
  rw [baseError, baseError, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => copyError_smul _ _ _ _ _ _ (replica p c) r

omit [DecidableEq V] in
theorem baseError_nonneg (D : ℝ) (hb : 0 < b) (d : V → ℝ) (σ : κ → ℝ)
    (A : κ → V → ℝ) (z p : κ × V → ℝ) : 0 ≤ baseError D b d σ A z p :=
  Finset.sum_nonneg fun _ _ => copyError_nonneg D hb _ _ _ _ _

theorem H_tangent (h : Network u v J D) (hb : 0 < b) (hd : Split.Box d)
    (σ : κ → ℝ) (A : κ → V → ℝ) (z p : κ × V → ℝ) :
    baseLine u v J b d σ A z p - baseError D b d σ A z p ≤
      H u v J b d σ A (z + p) - H u v J b d σ A z := by
  rw [baseLine, baseError, H, H, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun c _ => logCopy_tangent h hb hd _ _ _ (replica p c)

theorem H_raised_tangent (h : Network u v J D) (t : E → ℝ) (hb : 0 < b)
    (hd : Split.Box d) (B : Finset V) (σ : κ → ℝ) (A : κ → V → ℝ) (z p : κ × V → ℝ) (a : κ) :
    let x := decode b d (replica z a)
    let q := replica p a
    baseLine u v J b d σ A z p - baseError D b d σ A z p +
      testLine u v J t b d B x q - raisedError u v J t b d B x q - exceptional D B q ≤
      Amplify.A u v J t d B (decode b d (replica (z + p) a)) +
        (H u v J b d σ A (z + p) - H u v J b d σ A z) := by
  classical
  let x := decode b d (replica z a)
  let q := replica p a
  let k := testLine u v J t b d B x q - raisedError u v J t b d B x q - exceptional D B q -
    Amplify.A u v J t d B (decode b d (replica (z + p) a))
  have hs (c : κ) :
      copyLine u v J b d (σ c) (A c) (replica z c) (replica p c) -
        copyError D b d (σ c) (A c) (replica z c) (replica p c) + (if c = a then k else 0) ≤
      logCopy u v J b d (σ c) (A c) (replica (z + p) c) -
        logCopy u v J b d (σ c) (A c) (replica z c) := by
    by_cases hc : c = a
    · subst c
      rw [ite_eq_left rfl]
      have ht := logCopy_raised_tangent h t hb hd B (σ a) (A a) (replica z a) (replica p a)
      dsimp only [k, x, q] at ht ⊢
      rw [show replica (z + p) a = replica z a + replica p a from rfl]
      linarith only [ht]
    rw [ite_eq_right hc, add_zero]
    exact logCopy_tangent h hb hd _ _ _ (replica p c)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun c _ => hs c
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left, k, x, q] at hsum
  dsimp only [baseLine, baseError, H]
  linarith only [hsum]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
