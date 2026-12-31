module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Orbit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Apply the same pressure trajectory to the two copies separately.
The second transfer sees every term actually retained by the first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical
open Real (exp)
open Shield.Frontier.Letter (Anchored)
open Spherical.Pressure.Fusion (Budget degree)
variable {I J X Y A : Type} {G : Gas I} {S : Finset I} {H : Gas X}
    {T : Finset (Finset X)} {a : I → ℂ} {u : ℝ} {K j : ℕ}

namespace Level

variable [CommRing A] [Algebra ℂ A]
    {s : Level G S a H T Y J K j u} {P P' : Finset Y} {D D' : Finset I}
    {V V' : I → A} {W W' : J → A} {B p z c : ℝ} {m n : ℕ}

def output (s : Level G S a H T Y J K j u) (D : Finset I) (V : I → A) (W : J → A)
    (e : s.Choice P) :=
  s.fixed D V W e * (blocks H).partition (s.r.result W) (away H T e.occupied)

theorem double (φ : A →ₗ[ℂ] A →ₗ[ℂ] ℂ)
    (h₁ : s.Ready P D V W (φ.flip (G.partition V' D')))
    (h₂ : ∀ e : s.Choice P, s.Ready P' D' V' W' (φ (s.output D V W e)))
    (hj : j < m) (hu : 0 ≤ u) (hK : 8*K*u ≤ 1) (hz : 0 ≤ z) (hp : 0 ≤ p)
    (hc : G.partition a S = (c:ℂ)) (hc' : 0 ≤ c)
    (hd : D ⊆ S) (hl : ∀ i ∈ S, i ∉ D → ¬ s.Q.Apart P (s.U i)) (hP : P.card ≤ n)
    (hd' : D' ⊆ S) (hl' : ∀ i ∈ S, i ∉ D' → ¬ s.Q.Apart P' (s.U i)) (hP' : P'.card ≤ n)
    (more : ∀ e : s.Choice P, ∀ f : s.Choice P',
      Debit B (n+e.cost+f.cost) (allowance K u (j+1) m) (p*e.factor*f.factor) z
        (φ (s.output D V W e) (s.output D' V' W' f))) :
    Debit B n (allowance K u j m) p (c^2*z)
      (φ (G.partition V D) (G.partition V' D')) := by
  have hb : K*u ≤ 1 := by
    have hn : 0 ≤ (K:ℝ)*u := by positivity
    linarith
  have hn : 0 ≤ rate K u j := by unfold rate; positivity
  have he := allowance_le hu hK j m
  let t := allowance K u (j+1) m
  let r := rate K u j
  have ha : allowance K u j m = r+(r+(r+(r+t))) := allowance_next K u hj
  rw [ha] at he
  rw [ha,sq,mul_assoc]
  refine visit (φ := φ.flip (G.partition V' D')) h₁ hP hu hb (by linarith only [hn,he]) (mul_nonneg hc' hz) hp hc hc' hd hl ?_
  intro e
  exact visit (φ := φ (s.output D V W e)) (h₂ e) (hP'.trans (Nat.le_add_right _ _)) hu hb (by linarith only [hn,he])
    hz (mul_nonneg hp e.positive) hc hc' hd' hl' (more e)

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
