module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Input

/-! The Gaussian likelihood of a record is known from the indicated
pendants outside the distinguished plane. This gives a tower identity
for unnormalized mixtures at each fixed Gaussian observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

open QuantumFieldTheory.SpinField.Critical.Charge (spinProj Disc)

omit [Fintype T] [DecidableEq T] in
theorem continuous_signal (c : Fin N) : Continuous (signal (T := T) c) :=
  continuous_pi fun i => Variance.continuous_coordinate (Sum.inr i : Vertex T) c

omit [Fintype T] [DecidableEq T] in
theorem unit_signal (c : Fin N) (σ : Space N T) (i : T) : |signal c σ i| ≤ 1 :=
  Variance.abs_coordinate_le (Sum.inr i : Vertex T) c σ

variable {H : Space N T → ℝ} {c d : Fin N} {β h s : ℝ}
theorem mix_look (hab : a ≠ b) (hH : Continuous H) (hca : c ≠ a) (hcb : c ≠ b)
    (S : Finset T) (R : Finset (Vertex T)) (hr : ∀ i ∈ S, .inr i ∈ R)
    {F : Space N T → ℝ} (hF : Continuous F) (x : S → ℝ) :
    Price.mix S (Record.law H) (signal c) (look hab H F R) x =
      Price.mix S (Record.law H) (signal c) F x := by
  let g (σ : Space N T) := Noise.phi S (signal c σ) x
  have hg : Continuous g :=
    (Noise.continuous_phi S).comp ((continuous_signal c).prodMk continuous_const)
  have hk : Record.Known a b R g := by
    intro σ τ he
    apply prod_congr rfl
    intro i _
    have ey : signal c τ i = signal c σ i :=
      congrArg (fun z : Disc a b => z.val ⟨c, hca, hcb⟩) (he (.inr ↑i) (hr i i.property)).symm
    rw [ey]
  obtain ⟨M, hM⟩ := Record.exists_bound hg
  rw [Price.mix, Price.mix, ← Record.mean_eq_integral, ← Record.mean_eq_integral]
  exact Record.mean_known_look hab hH hF hk hg.measurable hM

theorem mix_full (hab : a ≠ b) (hH : Continuous H) (hca : c ≠ a) (hcb : c ≠ b)
    (S : Finset T) {F : Space N T → ℝ} (hF : Continuous F) (x : S → ℝ) :
    Price.mix S (Record.law H) (signal c) (look hab H F univ) x =
      Price.mix S (Record.law H) (signal c) F x :=
  mix_look hab hH hca hcb S univ (fun _ _ => mem_univ _) hF x

theorem refine_look (hab : a ≠ b) (hH : Continuous H) (hca : c ≠ a) (hcb : c ≠ b)
    {F : Space N T → ℝ} (hF : Continuous F) (hn : ∀ S σ, 0 ≤ look hab H F S σ) :
    Price.Refines (Record.law H) (signal c) (look hab H F univ)
      (fun ω => look hab H F (chosen ω)) := by
  refine ⟨fun _ => Record.continuous_look hab hH hF, fun _ _ => hn _ _, ?_⟩
  intro ω x
  rw [mix_full hab hH hca hcb _ hF,
    mix_look hab hH hca hcb (selected ω) (chosen ω) _ hF]
  intro i hi
  exact mem_map.mpr ⟨i, hi, rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
