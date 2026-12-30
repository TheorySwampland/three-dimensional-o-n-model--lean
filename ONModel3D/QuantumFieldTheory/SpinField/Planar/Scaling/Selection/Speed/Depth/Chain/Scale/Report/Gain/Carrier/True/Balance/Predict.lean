module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Separate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Localization of a pair of conditional means and its conditional
covariance to a smaller record with a possibly different origin. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Reading (project)
open UniqueCFT.Report (Law)
open Ladder (Level Table)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X A : Type} [Fintype X] [Fintype A] {m n N L : ℕ} {b : X → A}
    {D : Sensor X 0 L} {O : Sensor A 0 L} {ν : ProbabilityMeasure Ω}

variable {p : Law (Word X N)} {h : box n ⊆ box N} {ε M B ρ : ℝ} {F H : Word X N → ℝ}
    {k : ℕ}

omit [Fintype A]

variable {Y Z : Type} [Fintype Y] {q : Law Y} {u : Word X N → Y} {v : Y → Z}
    {f g : Y → ℝ}

theorem Shield.project (hs : Shield p b m h ε) (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^k)
    (hu : Image p q u) (ht : Sees (terminal b) (v ∘ u)) (hi : Sees (v ∘ u) (innerOutput b h))
    (hM : 0 < M) (hf : ∀ y, |f y| ≤ M)
    (hF : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) (f ∘ u)) :
    Moment p k (2*M*ρ) (fun x => expect p (terminal b) (f ∘ u) x - expect q v f (u x)) := by
  have he := hs.localize (u := v ∘ u) (F := f ∘ u) hk hρ hε hM (fun x => hf (u x)) hF ht hi
  exact he.dom fun x => le_of_eq (congrArg (fun z => |expect p (terminal b) (f ∘ u) x - z|)
    (hu.fibre v f x).symm)

theorem Shield.pair (hs : Shield p b m h ε) (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^k)
    (hu : Image p q u) (ht : Sees (terminal b) (v ∘ u)) (hi : Sees (v ∘ u) (innerOutput b h))
    (hM : 0 < M) (hf : ∀ y, |f y| ≤ M)
    (hF : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) (f ∘ u))
    (hB : 0 < B) (hg : ∀ y, |g y| ≤ B)
    (hG : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) (g ∘ u)) :
    Moment p k (20*M*B*ρ)
      (fun x => Balance.cov p (terminal b) (f ∘ u) (g ∘ u) x - Balance.cov q v f g (u x)) := by
  have hi₁ := (hs.project hk hρ hε hu ht hi hM hf hF).mul hB.le
    (expect_bound p (terminal b) (f := g ∘ u) (fun x => hg (u x)))
  have hi₂ := (hs.project hk hρ hε hu ht hi hB hg hG).mul hM.le
    (g := fun x => expect q v f (u x)) (fun _ => expect_bound q v hf _)
  have hi₃ := hs.project hk hρ hε hu ht hi (mul_pos hM hB)
    (f := fun y => f y * g y) (fun y => by
      rw [abs_mul]
      exact mul_le_mul (hf _) (hg _) (abs_nonneg _) hM.le)
    (fun x y e => congrArg₂ (· * ·) (hF x y e) (hG x y e))
  refine ((hi₃.sub (hi₁.add hi₂ hk) hk).mono (N := 20*M*B*ρ) (le_of_eq (by ring))).dom
    fun x => le_of_eq (congrArg abs ?_)
  simp only [Balance.cov,Function.comp_def]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
