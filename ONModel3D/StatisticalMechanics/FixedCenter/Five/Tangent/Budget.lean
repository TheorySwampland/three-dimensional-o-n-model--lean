module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Gaussian
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Compare
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Cost
import Mathlib.Tactic

/-! A scalar budget for all terms remaining in the forward comparison.
The angular and Gaussian tails are paid by the same exponential cutoff. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open Coordinate Linear Real Set

/-- `P` bounds each component of the displacement, `K` is the cutoff, `τ` the
smaller noise level, `L` the exceptional-site penalty. The last four arguments
are the shifted price, squared displacement, squared Jacobian and noise moment. -/
def estimate (D b K τ P L : ℝ) (n : ℕ) (k price move jac noise : ℝ) : ℝ :=
  ((4 * D ^ 2 + 4 + 4 * K ^ 2 + 2 * K) * scale b ^ 2 + 2 / τ ^ 2) * move +
    8 * scale b ^ 2 * P ^ 2 * exp (-K) * noise + 2 * jac +
    2 * scale b ^ 2 * P ^ 2 * (price + L * k + exp (Angular.price D 3) * n * exp (-K)) +
    (L + D ^ 2 / 2 * P) * k

variable {V E κ : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype κ]
    {u v : E → V} {J : E → ℝ} {D b ℓ τ P K : ℝ} {d w : V → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem exceptional_le (D : ℝ) (B : Finset V) {p : V → ℝ} (hp : ∀ i, |p i| ≤ P) :
    exceptional D B p ≤ D ^ 2 / 2 * P * B.card := by
  rw [exceptional, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [nsmul_eq_mul, mul_comm P] using
    Finset.sum_le_card_nsmul B (fun i => |p i|) P (fun i _ => hp i)

omit [DecidableEq V] in
theorem square_replica_le (p : κ × V → ℝ) (a : κ) :
    (∑ i, replica p a i ^ 2) ≤ square p :=
  Finset.single_le_sum (f := fun c => ∑ i, p (c, i) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)

theorem raisedError_le (h : Network u v J D) (hd : Split.Box d) (t : E → ℝ)
    (b L : ℝ) (B : Finset V) (hw : w ∈ Icc 0 d) (hK : 0 ≤ K) (a : κ)
    {p : κ × V → ℝ} (hp : ∀ i, |p (a, i)| ≤ P) :
    raisedError u v J t b d B w (replica p a) ≤
      2 * scale b ^ 2 * (K * square p +
        P ^ 2 * (Amplify.budget u v J t d B L w +
          exp (Angular.price D 3) * Fintype.card V * exp (-K))) := by
  have ht := Amplify.weighted_tail_le h hd t B L hw hK (sq_nonneg P)
    (l := fun i => replica p a i ^ 2) (fun i =>
      ⟨sq_nonneg _, sq_le_sq.mpr ((hp i).trans (le_abs_self _))⟩)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ht.trans (add_le_add_left (mul_le_mul_of_nonneg_left (square_replica_le p a) hK) _)

theorem error_le_estimate (h : Network u v J D) (hb : 0 < b) (hd : Split.Box d)
    (t : E → ℝ) (B : Finset V) (L : ℝ) {σ : κ → ℝ} (A : κ → V → ℝ)
    (hτ : 0 < τ) (hσ : ∀ c, τ ≤ σ c) (hK : 0 ≤ K) (hℓ : ℓ ≤ 1)
    (a : κ) (z : κ × V → ℝ) {p : κ × V → ℝ} (hp : ∀ c i, |p (c, i)| ≤ P)
    {Y : ℝ} (hY : 0 ≤ Y) :
    let w := decode b (fun c : κ × V => d c.2) z
    let x := decode b d (replica z a)
    L * B.card + (1 + ℓ) * (baseError D b d σ A z p + Y) +
      raisedError u v J t b d B x (replica p a) + exceptional D B (replica p a) ≤
    estimate D b K τ P L (Fintype.card V) B.card
      (Amplify.price u v J (fun e => 2 * t e) d L x) (square p) Y (noiseMoment σ A w) := by
  have hbase := baseError_le D b d A z K hτ hσ hp
  have hra := raisedError_le h hd t b L B (decode_mem_Icc hb hd (replica z a)) hK a (p := p) (hp a)
  have he := exceptional_le D B (p := replica p a) (hp a)
  have he' := mul_le_mul_of_nonneg_right (show 1 + ℓ ≤ 2 by linarith)
    (add_nonneg (baseError_nonneg D hb d σ A z p) hY)
  unfold Amplify.budget at hra
  dsimp only [estimate]
  linear_combination he' + 2 * hbase + hra + he

theorem estimate_le_lowerBound (h : Network u v J D) (hb : 0 < b) (hd : Split.Box d)
    (t : E → ℝ) (B : Finset V) (L : ℝ) {σ : κ → ℝ} (A : κ → V → ℝ)
    (hτ : 0 < τ) (hσ : ∀ c, τ ≤ σ c) (hK : 0 ≤ K) (hℓ : ℓ ≤ 1)
    (a : κ) {w p : κ × V → ℝ} (hw : ∀ c, replica w c ∈ Coordinate.box d)
    (hp : ∀ c i, |p (c, i)| ≤ P) (g : (V → ℝ) → V → ℝ) :
    let z := encode b (fun c : κ × V => d c.2) w
    testLine u v J t b d B (replica w a) (replica p a) -
      estimate D b K τ P L (Fintype.card V) B.card
        (Amplify.price u v J (fun e => 2 * t e) d L (replica w a)) (square p)
          (jacobianError g z) (noiseMoment σ A w) ≤
    lowerBound u v J t D b d σ A a B (L * B.card) ℓ g z p := by
  let d' := fun c : κ × V => d c.2
  let z := encode b d' w
  have hx : decode b d (replica z a) = replica w a := decode_encode hb (hw a)
  have hw' : w ∈ Coordinate.box d' := Coordinate.mem_box.mpr fun ⟨c, i⟩ => Coordinate.mem_box.mp (hw c) i
  have hx' : decode b d' z = w := decode_encode hb hw'
  have he := error_le_estimate h hb hd t B L A hτ hσ hK hℓ a z hp (jacobianError_nonneg g z)
  dsimp only [lowerBound] at he ⊢
  rw [hx, hx'] at he
  rw [hx]
  linarith only [he]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
