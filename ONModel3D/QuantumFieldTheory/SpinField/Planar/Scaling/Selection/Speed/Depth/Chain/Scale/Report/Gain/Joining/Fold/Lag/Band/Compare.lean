module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Sharp
import Mathlib.Tactic.Ring

/-! Use the arm over each child site before taking the coarse mean. Both appearances of the measured observable are the actual untruncated rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ]
    {K j k h i n : ℕ} {a δ P C : ℝ}
open PowerSeries WordJet
open Relay (System)

variable {Ω : Type} [Fintype Ω] {S : System Ω κ} {X O : Ω → Direction}
    {B R ρ γ σ ε c q : ℝ}
variable {I Y : Type} [Fintype Y] [Nonempty Y]
    {P₀ : I → System Ω κ} {F₀ : I → Ω → Direction}
    {W : I → Bool → ℝ} {y : Y → I} {v v' u : ℝ}

def Tested (S : I → System Ω κ) (X : I → Ω → Direction) (B R : ℝ)
    (n k j : ℕ) (ρ γ σ ε : ℝ) (W : I → Bool → ℝ) (y : Y → I) : Prop :=
  ∀ m, ∃ f g : Ω → Direction,
    Sharp (S (y m)) (X (y m)) (f-g) B R n k j ρ γ σ ε ∧
    |W (y m) true - coeff k (observed (S (y m)) B R f (X (y m)) n)| ≤ exp (-1*j) ∧
    |W (y m) false - coeff k (observed (S (y m)) B R g (X (y m)) n)| ≤ exp (-1*j)

def Matched (W : I → Bool → ℝ) (y : Y → I) (v v' δ : ℝ) : Prop :=
  (∀ i, |v - W i true| ≤ δ) ∧
    |(∑ m, W (y m) false) - Fintype.card Y * v'| ≤ Fintype.card Y * δ

theorem Tested.compare (h : Tested P₀ F₀ B R n k j ρ γ σ ε W y)
    (hp : Rate ρ γ σ u c q) (hn : u*j ≤ n) (hε : 0 ≤ ε) (hc : 4*ε ≤ c)
    (hl : ∀ m : Y, ∀ i < n, ∀ b h, h ≤ k →
      |coeff h ((P₀ (y m)).column B R (F₀ (y m)) i b)| ≤ exp (ε*j))
    (hv : Matched W y v v' (exp (-1*j))) :
    |v-v'| ≤ 4*exp (-1*j) + (1+coefficient κ k q)*exp (-(c/2)*j) := by
  let A := (1+coefficient κ k q)*exp (-(c/2)*j)
  have hm (m : Y) : |v - W (y m) false| ≤ 3*exp (-1*j) + A := by
    obtain ⟨f,g,hs,hf,hg⟩ := h m
    have he := hs.bound hp hn hε hc (hl m)
    rw [observed_sub,map_sub] at he
    let p := fun O => coeff k (observed (P₀ (y m)) B R O (F₀ (y m)) n)
    have ht := (abs_sub_le v (W (y m) true) (W (y m) false)).trans
      (add_le_add (hv.1 _) ((abs_sub_le _ (p f) _).trans
        (add_le_add hf ((abs_sub_le _ (p g) _).trans
          (add_le_add he ((abs_sub_comm ..).trans_le hg))))))
    exact ht.trans_eq (by unfold A; ring)
  exact (mean_parent _ hm hv.2).trans_eq (by unfold A; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
