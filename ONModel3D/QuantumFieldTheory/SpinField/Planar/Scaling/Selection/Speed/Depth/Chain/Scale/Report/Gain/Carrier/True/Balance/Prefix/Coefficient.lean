module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Adjust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Project
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass a change of observation through the normalized response coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open scoped Classical

variable {X A B : Type} [Fintype X] {m n N k : ℕ} {b : Site → X → A} {c : Site → X → B}
    {p : Law (Word X N)} {h : box n ⊆ box N} {M D ε ρ : ℝ}
    {F G : Word X N → ℝ} {v : ↥(box N)}
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
variable {I J : Type} {u : Word X N → I} {w : Word X N → J} {d : ℕ} {S : ↥(box N) → Prop}

theorem read_near
    (hc : ∀ {B : ℝ} {Z : Word X N → ℝ}, 0 < B → (∀ x, |Z x| ≤ B) → ReadsOn S Z →
      Moment p k (ρ*B) (fun x => expect p u Z x - expect p w Z x))
    (hM : 0 < M) (hD : 0 < D)
    (hf : ∀ x, |F x| ≤ M) (hF : ReadsOn S F)
    (hg : ∀ x, |G x| ≤ D) (hG : ReadsOn S G) :
    Fibre.Near p u w k d M D ρ F F G G := by
  intro i _
  let g := fun x => G x*F x^i
  have hb (x) : |g x| ≤ D*M^i := by
    unfold g
    rw [abs_mul,abs_pow]
    exact mul_le_mul (hg x) (pow_le_pow_left₀ (abs_nonneg _) (hf x) i) (by positivity) hD.le
  have hu : ReadsOn S g := by
    intro x y hxy
    unfold g
    rw [hG x y hxy,hF x y hxy]
  refine ((hc (by positivity) hb hu).mono (le_of_eq (mul_assoc ..).symm)).dom ?_
  intro x
  rw [Fibre.raw_coeff,Fibre.raw_coeff,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (i.factorial:ℝ)⁻¹)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _))

theorem responses_read
    (hc : ∀ {B : ℝ} {Z : Word X N → ℝ}, 0 < B → (∀ x, |Z x| ≤ B) → ReadsOn S Z →
      Moment p (2^d*k) (ρ*B) (fun x => expect p u Z x - expect p w Z x))
    (hk : 0 < k) (hρ : 0 ≤ ρ) (hM : 0 < M) (hD : 0 < D)
    (hf : ∀ x, |F x| ≤ M) (hF : ReadsOn S F)
    (hg : ∀ x, |G x| ≤ D) (hG : ReadsOn S G) :
    Moment p k (Fibre.loss d*ρ*D*M^d)
      (fun x => Fibre.response p u d F G x - Fibre.response p w d F G x) := by
  refine Fibre.continuity hk hρ (Moment.uniform _ _ hM.le hf)
    (Moment.uniform _ _ hM.le hf) (Moment.uniform _ _ hD.le hg) ?_
    (read_near hc hM hD hf hF hg hG)
  exact read_near hc hM zero_lt_one hf hF (fun _ => by simp) (fun _ _ _ => rfl)

theorem Barrier.adapt [Nonempty X] (hs : Barrier p b m h ε) (ht : Barrier p c m h ε)
    (hv : v.val ∈ box m) (he : ∀ i, i ≠ v.val → ∀ x y, b i x = b i y ↔ c i x = c i y)
    (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^(2^d*k)) (hM : 0 < M) (hD : 0 < D)
    (hf : ∀ x, |F x| ≤ M) (hF : ReadsOn (fun i : ↥(box N) => i.val ∉ domain n) F)
    (hg : ∀ x, |G x| ≤ D) (hG : ReadsOn (fun i : ↥(box N) => i.val ∉ domain n) G) :
    Moment p k (Fibre.loss d*(8*(Fintype.card X:ℝ)*ρ)*D*M^d)
      (fun x => Fibre.response p (chart b) d F G x - Fibre.response p (chart c) d F G x) :=
  responses_read (fun hB hb hZ => hs.adjust ht hv he (by positivity) hρ hε hB hb hZ)
    hk (by positivity) hM hD hf hF hg hG

theorem Barrier.project {Y : Type} [Fintype Y] {q : Law Y} {π : Word X N → Y} {z : Y → I}
    {f g : Y → ℝ} (hs : Barrier p b m h ε) (hp : Image p q π)
    (ht : Sees (chart b) (z ∘ π)) (hi : Sees (z ∘ π) (localChart b h))
    (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^(2^d*k)) (hM : 0 < M) (hD : 0 < D)
    (hf : ∀ y, |f y| ≤ M) (ha : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) (f ∘ π))
    (hg : ∀ y, |g y| ≤ D) (hr : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) (g ∘ π)) :
    Moment p k (Fibre.loss d*(2*ρ)*D*M^d)
      (fun x => Fibre.response p (chart b) d (f ∘ π) (g ∘ π) x -
        Fibre.response q z d f g (π x)) := by
  simp_rw [← Fibre.image hp z f g]
  refine responses_read ?_ hk (by positivity) hM hD (fun x => hf (π x)) ha (fun x => hg (π x)) hr
  intro B Z hB hb hZ
  exact (hs.localize (by positivity) hρ hε hB hb hZ ht hi).mono (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
