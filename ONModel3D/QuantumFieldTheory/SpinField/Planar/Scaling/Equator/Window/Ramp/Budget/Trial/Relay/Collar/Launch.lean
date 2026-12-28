module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Ambient
import Mathlib.Tactic.Linarith

/-! A uniform trial preparation from estimates solely on one finite
free cube. The moment and deletion constants are independent of
the active center, the outer wall, and all histories. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos betaChi_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Plan.Scale

variable {ν μ η : State} {o : Site} {α C K N h x A B H : ℝ} {l d q r p : ℕ}
open LayerBridge.Surface

/-- Prepared data uniformly in the level, the center and the ambient graph. -/
def Ready (ν : State) (α C K h N : ℝ) : Prop :=
  ∀ {x : ℝ} {r : ℕ} {η : State} {o : Site} {T J : Finset Site},
    Level ν α C N h r x →
    FreeExterior η (move o (box (128 * wallRadius r N α h x))) →
    neighborhood (move o (box (wallRadius r N α h x))) ⊆ T →
    neighborhood T \ T ⊆ J → Updates betaChi T η →
      Prepared ν (localLaw o (wallRadius r N α h x)) η o T J α K N h x r (1 / N ^ 49)

/-- The two large-separation estimates in their local free reference. -/
structure Estimates (ν : State) (p : ℕ) (A B : ℝ) : Prop where
  nonneg : 0 ≤ A ∧ 0 ≤ B
  square : ∀ (o : Site) (l d : ℕ), 1 ≤ l → 128 * l ≤ d →
    Square (localLaw o d) (localLaw o d) o l d p A
  variation : ∀ (o : Site) (l d : ℕ), 1 ≤ l → 128 * l ≤ d →
    PredictionBound ν (localLaw o d) (localLaw o d) o l d p B

theorem fit_large (t : Level ν α C N h r x)
    (u : TrialThreshold α C (4 * C * K) N h) (hk : 1 ≤ K) :
    128 * (expansion C K * trialRadius r N α h x + 1) ≤ wallRadius r N α h x := by
  have hx := t.start.trans t.order.1.le
  have hl : 1 ≤ trialRadius r N α h x := radius_pos t.inner t.large.le hx
  refine le_trans (b := 128 * (expansion C K + 1) * trialRadius r N α h x) ?_ ?_
  · rw [mul_assoc, add_mul, one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hl _)
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  push_cast
  refine (mul_le_mul (radius_bound t.inner t.large.le hx).2 (size t u hk)
    (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg t.pos.le _))).trans ?_
  rw [mul_assoc, ← Real.rpow_add t.pos]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le t.large.le
    (by linarith only [t.narrow, t.reserve])) (Nat.cast_nonneg _)

theorem ready_of_rates {M : ℝ} (u : TrialThreshold α C (4 * C * K) N h)
    (hk : 1 ≤ K) (hH : 0 ≤ H) (hm : 1 ≤ M)
    (hdm : ∀ (η : State) (o : Site) (d : ℕ), 1 ≤ d →
      FreeExterior η (move o (box (128 * d))) →
        Dominates η (localLaw o d) (move o (box (32 * d))) M)
    (h₁ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → FirstRate ν o l d K)
    (h₂ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → SecondRate ν o l d H)
    (hp : Even p) (hp' : p ≠ 0) (he : Estimates ν p A B)
    (hu : (M * constant A B C H K) ^ p * N ^ (-(epsilon α * h) / 4 * p) ≤ 1 / N ^ 49) :
    Ready ν α C K h N := by
  intro x r η o T J t hη hd hj hT
  let l := trialRadius r N α h x
  let d := wallRadius r N α h x
  let q := expansion C K
  let μ := localLaw o d
  have hl : 1 ≤ l := radius_pos t.inner t.large.le (t.start.trans t.order.1.le)
  have hs := radius_pos t.inner t.large.le t.start
  have hq : 1 ≤ q := expansion_pos t.growth.constant hk
  have h₃ : l ≤ q * l := Nat.le_mul_of_pos_left l hq
  have hf : 128 * (q * l + 1) ≤ d := fit_large t u hk
  have ht : l ≤ d := t.radii.2.1.le
  have a : FreeReference ν μ (move o (box d)) :=
    FreeReference.local_box t.growth.free o (hl.trans ht)
  have hw := h₁ o l d hl ht
  have hi := h₁ o (2 * radius r N x) d (by omega) ((room_twice t).trans ht)
  have hv := h₂ o l d hl ht
  have hz := hw.small t u hk le_rfl μ
  have hB := bounds t.growth hl hq (expansion_le C K) (by omega : q * l + 1 ≤ d) a
    (hz.trans (by norm_num)) (h₁ o l _ hl h₃) hv hp hp' he.nonneg.1 he.nonneg.2 hH
    (he.square o l d hl (by omega)) (he.variation o _ d (by omega) hf)
  have hE := full_moment t.growth hl ht a hp hp' hz hH (hv.actual μ ht) hB
  have hE' := local_transfer (hdm η o d (hl.trans ht) hη) hm hl ht hp hp' hE
  have hc : 0 ≤ constant A B C H K := factor_nonneg hB.nonneg.1 hB.nonneg.2 hH
  refine Prepared.weaken (Prepared.of_moment t a (first_pos t.growth hl ht a)
    (hw.wired t u hk le_rfl a) (hi.wired t u hk (room_twice t) a) hd hj hT hp
    (mul_nonneg (zero_le_one.trans hm) hc) ?_) hu
  rw [mul_assoc]
  exact hE'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar
end
