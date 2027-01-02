module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Bundle.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Bundle.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Bundle.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Total

/-! Restore unit radius once per product. The order in which the observation parameters are chosen is the same for all shorter words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Bundle

open Finset TreeJet WordJet
open WordJet.Refine (triangle)
open scoped Classical

variable {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι] {S : Finset Site}
    {I : ι → Type} [∀ i, Fintype (I i)]
    {Q : Model (↥S → A)} {k : ℕ} {r s M B η E δ τ : ℝ}
    {U : ι → Set Site} {T : ∀ i, Kernel (↥S → A) (I i)}
    {f g : ι → (↥S → A) → Direction}

open Filter Real
open Exchange.Cost (Rate)

variable {P j : ℕ} {H C D σ : ℝ}

def Permits (P j : ℕ) (H C D : ℝ) : Prop :=
  ∀ n ≤ P, ∀ σ δ : ℝ, σ ≤ 1 → δ ≤ 1 →
      exp (σ*j) * (((1+δ) * (n * exp (-D*j)) + 2*exp (-D*j))*exp (H*j)^n +
        exp (-D*j)*n*exp (H*j)^n) ≤ exp (-C*j)

theorem permits (P : ℕ) (hH : 0 ≤ H) (hD : P*H+C+2 ≤ D) :
    ∀ᶠ j : ℕ in atTop, Permits P j H C D :=
  terminal_price P hH hD

theorem direct {J : ι → Type} [∀ i, Fintype (J i)]
    {V : ∀ i, Kernel (↥S → A) (J i)}
    {u : ∀ i, J i → Direction} {v : ∀ i, I i → Direction}
    (hH : 0 ≤ H) (hσ : 0 < σ) (hσ' : σ ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hP : Fintype.card ι ≤ P) (hp : Permits P j H C D)
    (ha : Q.Faithful (Kernel.independent T) k (Arm.test σ k j) δ (exp (-D*j)))
    (hd : Pairwise fun i l => Disjoint (U i) (U l))
    (h : ∀ i, Relay.Positive.Leg Q (T i) (V i) (U i) k 1 (exp (H*j)) (exp (-D*j)) (u i) (v i)) :
    testNorm k 1 (Q.law (∏ i, report (T i) (v i)) - Q.law (∏ i, report (V i) (u i))) ≤ exp (-C*j) := by
  have h₁ := terminal (one_le_exp_iff.mpr (mul_nonneg hH (Nat.cast_nonneg _)))
    (exp_pos _).le (TreeJet.test_le hσ k j) hδ ha hd h
  exact (Exchange.Assembly.expand _ hσ k j).trans
    ((mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans (hp _ hP σ δ hσ' hδ'))

def Small (p : Rate k) (P j : ℕ) : Prop :=
  ∀ n ≤ P,
    exp (p.low*j) * (p.η j*n*p.M j^n +
      (((1+Wedge.tolerance k)*(n*(506*p.B j^5*p.E j)) + 2*p.τ j)*p.B j^n +
        p.η j*n*p.M j^n)) ≤ exp (-(p.decay/2)*j)

theorem small (p : Rate k) (hl : 8*((P:ℝ)+6)*p.low ≤ p.decay)
    (hm : 2*(P*p.cap+2) ≤ p.power) : ∀ᶠ j : ℕ in atTop, Small p P j :=
  trial_price p hl hm

theorem calibrated {p : Rate k} (hr : p.Late j)
    (hP : Fintype.card ι ≤ P) (hp : Small p P j)
    (ha : Q.Faithful (Kernel.independent T) k (p.s j) (Wedge.tolerance k) (p.τ j))
    (hd : Pairwise fun i l => Disjoint (U i) (U l))
    (h : ∀ i, ∃ u v, Exchange.Projection.Pair Q (T i) (U i) k (p.r j) (p.s j)
      (p.M j) (p.B j) (p.η j) (p.E j) (f i) (g i) u v ∧
      Q.fare (T i) k (p.s j) (u-v) ≤ 506*(p.B j)^5*p.E j) :
    testNorm k 1 (Q.law (∏ i, f i) - Q.law (∏ i, g i)) ≤ exp (-(p.decay/2)*j) := by
  have h₁ := trial hr.bounds ha hd h
  exact (Exchange.Assembly.expand _ p.low_pos k j).trans
    ((mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans (hp _ hP))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Bundle
end
