module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Double
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The retained graph at one end is a legitimate exterior for
every step at the other end. Only the terminal scalar evaluation
needs a bound involving both graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Real (exp)
open Level (rate)

inductive Retained (c : ℕ → ℝ) (K m : ℕ) (u B : ℝ) : ℕ → ℕ → ℝ → ℂ → Prop
  | last {n : ℕ} {p : ℝ} {x : ℂ} (h : ‖x‖ ≤ B*p*c m^2) : Retained c K m u B m n p x
  | visit {I J X Y A : Type} [CommRing A] [Algebra ℂ A]
      {G : Gas I} {H : Gas X} {S : Finset I} {T : Finset (Finset X)} {a : I → ℂ}
      {j n : ℕ} {p : ℝ} {P P' : Finset Y} {D D' : Finset I} {V V' : I → A} {W W' : J → A}
      (s : Level G S a H T Y J K j u) (φ : A →ₗ[ℂ] A →ₗ[ℂ] ℂ)
      (h₁ : s.Ready P D V W (φ.flip (G.partition V' D')))
      (h₂ : ∀ e : s.Choice P, s.Ready P' D' V' W' (φ (s.output D V W e)))
      (hj : j < m) (hp : 0 ≤ p) (hc : G.partition a S = (c j:ℂ)) (hc' : 0 ≤ c j)
      (hd : D ⊆ S) (hl : ∀ i ∈ S, i ∉ D → ¬ s.Q.Apart P (s.U i)) (hP : P.card ≤ n)
      (hd' : D' ⊆ S) (hl' : ∀ i ∈ S, i ∉ D' → ¬ s.Q.Apart P' (s.U i)) (hP' : P'.card ≤ n)
      (more : ∀ e : s.Choice P, ∀ f : s.Choice P',
        Retained c K m u B (j+1) (n+e.cost+f.cost) (p*e.factor*f.factor)
          (φ (s.output D V W e) (s.output D' V' W' f))) :
      Retained c K m u B j n p (φ (G.partition V D) (G.partition V' D'))

variable {c : ℕ → ℝ} {K m j n : ℕ} {u B p : ℝ} {x : ℂ}

def normalization (c : ℕ → ℝ) (j m : ℕ) := ∏ i ∈ Ico j (m+1), c i ^ 2

theorem Retained.debit (h : Retained c K m u B j n p x) (hu : 0 ≤ u) (hk : 8*K*u ≤ 1) :
    Debit B n (allowance K u j m) p (normalization c j m) x := by
  induction h with
  | last h =>
    rw [show allowance K u m m = 0 by simp [allowance,Translation.Attach.sumRate],
      show normalization c m m = c m ^ 2 by simp [normalization]]
    exact .stop h
  | visit s φ h₁ h₂ hj hp hc hc' hd hl hP hd' hl' hP' _ ih =>
    unfold normalization
    rw [prod_eq_prod_Ico_succ_bot (Nat.lt_succ_of_lt hj)]
    exact Level.double φ h₁ h₂ hj hu hk (prod_nonneg fun _ _ => sq_nonneg _) hp hc hc'
      hd hl hP hd' hl' hP' ih

open Spherical.Pressure (Tower)
variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {r C L : ℝ}

def scalar (w : Tower V m r C L) (x : ∀ i, V i) (j : ℕ) := exp (w.count j * w.P j (x j))

theorem Retained.bound (w : Tower V m r C L) (x : ∀ i, V i)
    (hx : ∀ i < m, x (i+1) = w.T i (x i)) (hs : ∀ i ≤ m, ‖x i‖ ≤ r+r)
    {G : ℝ} (h : Retained (scalar w x) K m u B 0 n 1 (G:ℂ))
    (hB : 0 ≤ B) (hu : 0 ≤ u) (hk : 8*K*u ≤ 1) :
    G ≤ B*exp n * w.Z 0 (x 0)^2 := by
  apply paired w x hx hs hB hu hk
  have he := h.debit hu hk
  rw [normalization,← range_eq_Ico,prod_pow] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
