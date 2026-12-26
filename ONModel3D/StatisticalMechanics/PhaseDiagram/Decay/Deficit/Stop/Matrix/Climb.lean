module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Recover

/-! Splitting the full heat into rising, lower and covered rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

open Walk (Entry)

variable {g : Fin K → Record K → ℝ} {l : ℝ} {ι : Type}

def speed (l : ℝ) := √2 * √(16 * Real.exp 1 * (4*l))

theorem speed_nonneg (l : ℝ) : 0 ≤ speed l := by unfold speed; positivity

def gain (P : Board μ s w R K J) (S : Low.Stop P.T) (g : Fin K → Record K → ℝ)
    (ξ : Record K) (k : Fin K) : ℝ :=
  if k.val < S.time ξ then P.T.riseGain k ξ (g k ξ) else 0

theorem gain_sq (S : Low.Stop P.T) (hl : 0 ≤ l)
    (hg : ∀ k ξ, 0 ≤ g k ξ ∧ g k ξ ^ 2 ≤ l/P.m) (ξ : Record K) (k : Fin K) :
    0 ≤ P.gain S g ξ k ∧ P.gain S g ξ k ^ 2 ≤ (4*l)/P.m := by
  unfold gain
  split_ifs with hk
  · have h₁ := P.T.riseGain_le (S.small ξ k hk) (hg k ξ).1
    refine ⟨h₁.1,(pow_le_pow_left₀ h₁.1 h₁.2 2).trans ?_⟩
    rw [mul_pow,mul_div_assoc]
    nlinarith [(hg k ξ).2]
  · rw [zero_pow two_ne_zero]
    exact ⟨le_rfl,by positivity⟩

def lower (P : Board μ s w R K J) (g : Fin K → Record K → ℝ)
    (j : Fin K) (ξ : Record K) (x y : Entry ↥(slab s w R)) :=
  P.T.heat P.Q j ξ x y - P.rise j ξ (g j ξ) x y

theorem AtStop.split (h : AtStop (P := P) S act) (g : Fin K → Record K → ℝ)
    (ξ : Record K) (k : Fin K) (x y : Entry ↥(slab s w R)) :
    (if k.val < S.time ξ then P.T.heat P.Q k ξ else 0) x y =
      P.gain S g ξ k * halted act P.G k ξ ⟨x.1+1,Fin.cons (P.site k) x.2⟩ y +
      (if k.val < S.time ξ then P.lower g k ξ else 0) x y := by
  simp only [gain,halted,h.on ξ k.isLt.le]
  split_ifs with hk
  · rw [min_eq_left hk.le,lower,rise,Walk.prepend,add_sub_cancel]
  · simp

theorem marked_final (P : Board μ s w R K J) (act : ℕ → Record K → Prop)
    (I I' : Mark R) (ξ : Record K) :
    markedMatrix (I.label s w) (I'.label s w)
      (pairMatrix (J := J) P.site P.m P.Λ.A P.Λ.L P.Λ.T P.Λ.height P.Λ.v
        (fun k r x r' y => halted act P.G k ξ ⟨r,x⟩ ⟨r',y⟩)) = P.rectangle act I I' ξ K := by
  ext a b
  have h₁ : min K (min (Report.final a) (Report.final b)) = min a.2.2.val b.2.2.val :=
    min_eq_right ((min_le_left _ _).trans (Nat.lt_succ_iff.mp a.2.2.isLt))
  simp only [markedMatrix,pairMatrix,rectangle,Schatten.cross,coeff,labelWeight,Matrix.of_apply,h₁]
  by_cases ha : Marked (I.label s w) a.2.1 <;> by_cases hb : Marked (I'.label s w) b.2.1 <;>
    simp [ha,hb,Report.table]
  ring

def Covers (P : Board μ s w R K J) (I : Mark R)
    (Q : ι → Fin K × Cell J K ↥(slab s w R) → Prop) : Prop :=
  ∀ (k : Fin K) (a : Cell J K ↥(slab s w R)), k.val < a.2.2.val → P.coeff I a ≠ 0 →
    ¬ (a.1.val + 1 ≤ J ∧ Rising P.Λ.A P.Λ.L P.Λ.T P.site P.Λ.height k a.2.1) →
    ∃ i, Q i (k,a)

def portion (P : Board μ s w R K J) (S : Low.Stop P.T) (I I' : Mark R)
    (q : Fin K × Cell J K ↥(slab s w R) → Prop) (ξ : Record K) :=
  norm 4 (Schatten.rows q (P.noise I I' (S.time ξ) ξ))

theorem climb [Fintype ι] [DecidableEq ι] (hs : AtStop (P := P) S act)
    (hm : ∀ x, count P.site x K ≤ P.m) (hJ : J ≤ 2*P.m) (hl : 0 ≤ l)
    (hg : ∀ k ξ, 0 ≤ g k ξ ∧ g k ξ ^ 2 ≤ l/P.m) (I I' : Mark R)
    {Q : ι → Fin K × Cell J K ↥(slab s w R) → Prop} (hc : P.Covers I Q) (ξ : Record K) :
    P.stack I I' (S.time ξ) ξ ≤
      speed l * P.Λ.v * norm 4 (P.rectangle act I I' ξ K) +
      stackFee S P.site P.m J P.Λ I I' (P.lower g) ξ +
      ∑ u, P.portion S I I' (Q u) ξ := by
  have h := climb_norm P.Λ.one_le P.Λ.height P.Λ.v_pos hm hJ (by positivity : 0 ≤ 4*l)
    (gain_sq S hl hg ξ) (I.label s w) (I'.label s w)
    (G := fun k => halted act P.G k ξ) (fun k r π x b => P.T.pairTable_perm P.Q ξ _ r π x b)
    (Φ := fun k => if k.val < S.time ξ then P.T.heat P.Q k ξ else 0)
    (X := fun k => if k.val < S.time ξ then P.lower g k ξ else 0) (hs.split g ξ) Q hc
  rw [marked_final,Real.sqrt_mul (show 0 ≤ 16 * Real.exp 1 * (4*l) by positivity),
    Real.sqrt_sq P.Λ.v_pos.le,← mul_assoc] at h
  exact h

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
