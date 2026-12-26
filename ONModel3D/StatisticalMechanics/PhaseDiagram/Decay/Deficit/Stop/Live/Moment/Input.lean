module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Mask.Short
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Second

/-! Endpoint version of the stopped low-order estimates. The provisional
bounds on the two gaps are charged only after multiplication by an
unmarked row norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten Endpoint

variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] {T : Schatten.Tree Ω}
  {K m : ℕ} {site : Fin K → V}

/-- An observed family together with the site of each report. -/
structure ActiveFamily (T : Schatten.Tree Ω) (site : Fin K → V) (m : ℕ) where
  F : Ω → Flow V K
  step : V × Fin m ≃ Fin K
  start : V → Fin m → ℕ
  γ : Ω → Fin K → ℝ
  δ₁ : Ω → Fin K → V → ℝ
  δ₂ : Ω → Fin K → V → V → ℝ
  ε : ℕ → Ω → ℝ
  c : Fin K → Ω → ℝ
  l : ℝ
  N : ℕ
  law : Family T ε F c step start γ δ₁ δ₂ l N
  label : ∀ x u, site (step (x,u)) = x
  count : ∀ x, count site x K ≤ m
  small : l ≤ 4
  known : ∀ k : Fin K, T.Known k.val fun ω => γ ω k
  same : ∀ ω ω', (F ω).three 0 = (F ω').three 0
  regular : T.Regular (1/4)
  noise : Row.Noise T K ε

namespace ActiveFamily

variable (G : ActiveFamily T site m)

theorem read (k : Fin K) : site k = (G.step.symm k).1 := by
  obtain ⟨⟨x,u⟩,rfl⟩ := G.step.surjective k
  rw [G.label,Equiv.symm_apply_apply]

def err₁ (I : V → Prop) (ω : Ω) : ℝ :=
  errOne (G.F ω) m (maskOne site m (G.δ₁ ω)) G.l G.N I

def err₂ (I : V → Prop) (ω : Ω) : ℝ :=
  errTwo (G.F ω) m (maskTwo site m (G.δ₂ ω)) G.l G.N I

def total (s : V → ℕ) (I : V → Prop) (ω : Ω) : ℝ :=
  changes (G.F ω) (G.γ ω) site G.start s I

/-- All terms on the right of the two moment inequalities. The bound
`u` includes the strong mark and the provisional constant. -/
structure Input (p : ℝ) (I : V → Prop) (a u : ℝ) : Prop where
  positive : 1 ≤ p
  nonneg : 0 ≤ a
  small : a ≤ 1
  bound : 0 ≤ u
  two : ∀ ω, norm 4 (keep (fun _ y => I y) (Matrix.of ((G.F ω).two 0))) ≤ u
  three : ∀ ω, startThree (G.F ω) I ≤ u
  one : T.moment p (G.err₁ I) ≤ u
  second : T.moment p (G.err₂ I) ≤ u
  pair : a * T.moment p (fun ω => gapTwo (G.F ω) G.start I) ≤ u
  triple : a * T.moment p (fun ω => gapThree (G.F ω) G.start I) ≤ u
  short : ∀ {s}, Active site G.step G.start s → ∀ ω, Short (G.F ω) s a
  four : ∀ {s}, Active site G.step G.start s →
    T.moment p (fun ω => norm 2 (keep (fun b _ => I b.2) (rowsThree (G.F ω) s))) ≤ u

variable {G} {p a u : ℝ} {I : V → Prop} {s : V → ℕ}

theorem Input.row (H : G.Input p I a u) {X Y Z : Ω → ℝ}
    (hY : a * T.moment p Y ≤ u) (hZ : T.moment p Z ≤ u)
    (hX : ∀ ω, 0 ≤ X ω) (h : ∀ ω, X ω ≤ √2 * √G.l * (Y ω + u) + Z ω) :
    T.moment p (fun ω => a * X ω) ≤ 9 * u := by
  have ha := H.nonneg
  have hu := H.bound
  have hL := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg G.l)
  have h₁ := mul_le_mul_of_nonneg_right (root_gain_le G.small) (mul_nonneg ha hu)
  have h₂ := mul_le_mul_of_nonneg_left hY hL
  have h₃ := mul_le_mul_of_nonneg_right (root_gain_le G.small) hu
  have h₄ := (mul_le_mul_of_nonneg_left hZ ha).trans (mul_le_of_le_one_left hu H.small)
  have h₅ := mul_le_of_le_one_left hu H.small
  have h₆ := moment_four (T := T) H.positive (X := fun ω => a * X ω) (Y := Y) (Z := Z)
    (W := fun _ => 0) (U := fun _ => 0) (a := √2 * √G.l * a) (b := a) (c := 0) (d := 0)
    (e := √2 * √G.l * (a * u)) (mul_nonneg hL ha) ha le_rfl le_rfl
    (mul_nonneg hL (mul_nonneg ha hu)) (fun ω => mul_nonneg ha (hX ω))
    fun ω => by linarith only [mul_le_mul_of_nonneg_left (h ω) ha]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem Input.first_row (H : G.Input p I a u) (hs : Active site G.step G.start s) :
    T.moment p (fun ω => a * norm 4 (keep (fun _ x => I x) ((G.F ω).rowOne s))) ≤ 9 * u := by
  refine H.row H.pair H.one (fun _ => norm_nonneg 4 _) fun ω => ?_
  refine (hs.rowOne (G.law.observed ω) le_rfl (Nat.le_succ _) I).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (H.two ω))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) le_rfl

theorem Input.second_row (H : G.Input p I a u) (hs : Active site G.step G.start s) :
    T.moment p (fun ω => a * norm 4 (keep (fun _ c => I c.1) ((G.F ω).rowTwo s))) ≤ 9 * u := by
  refine H.row H.triple H.second (fun _ => norm_nonneg 4 _) fun ω => ?_
  refine (hs.rowTwo (G.law.observed ω) (G.law.symmetric ω) le_rfl (Nat.le_succ _) I).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (H.three ω))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) le_rfl

end ActiveFamily

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
