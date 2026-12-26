module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Meter
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Moment

/-! The simultaneous moment bound on the stopped column and its noise, valid at every
exponent needed by the interior thresholds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open scoped Classical

variable {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
  {Λ : Scale V} {τ : ℝ}

namespace Column

variable (B : Column S V) (P : Panel B.site m J Λ ι) (I : Option (Set V))

local notation "c" => weight B.site m J Λ I

/-- The maximum over all times, outside the whole row sum. -/
def peak (w : Cell J K V → ℝ) (ξ : Record K) : ℝ :=
  univ.sup' univ_nonempty fun k : Fin (K+1) => ‖B.path w k.val ξ‖

/-- The square function of the noise. -/
def pulse (w : Cell J K V → ℝ) (ξ : Record K) : ℝ :=
  Report.variation (B.noise w) ξ

omit [DecidableEq V] in
theorem le_peak (w : Cell J K V → ℝ) (ξ : Record K) {k : ℕ} (hk : k ≤ K) :
    ‖B.path w k ξ‖ ≤ B.peak w ξ :=
  le_sup' (fun i : Fin (K+1) => ‖B.path w i.val ξ‖)
    (mem_univ (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (K+1)))

omit [DecidableEq V] in
theorem peak_nonneg (w : Cell J K V → ℝ) (ξ : Record K) : 0 ≤ B.peak w ξ :=
  (norm_nonneg _).trans (B.le_peak w ξ le_rfl)

omit [DecidableEq V] in
theorem peak_le (w : Cell J K V → ℝ) (ξ : Record K) : ∃ k ≤ K,
    B.peak w ξ ≤ ‖B.path w 0 ξ‖ + ‖Report.partialSum (B.noise w) k ξ‖ +
      ‖Report.partialSum (B.trail w) k ξ‖ := by
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' univ_nonempty
    (fun i : Fin (K+1) => ‖B.path w i.val ξ‖)
  refine ⟨k.val,Nat.le_of_lt_succ k.isLt,?_⟩
  rw [peak,hk,B.path_eq _ _ (Nat.le_of_lt_succ k.isLt),← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

variable {B P I} {a : Record K → ℝ}

theorem Meter.push (h : B.Meter P I τ a) {A : ℝ} (hA : strength Λ.v τ ≤ A ^ 2)
    (ξ : Record K) :
    (∑ k, ‖B.noise c k ξ‖ ^ 2) ≤ (A * B.peak c ξ)^2 +
      4 * P.pieces (B.noise c) ξ + a ξ ^ 2 := by
  rw [mul_pow]
  exact (h.noise_le ξ).trans (add_le_add (add_le_add
    (mul_le_mul hA (pow_le_pow_left₀ (norm_nonneg _) (B.le_peak c ξ le_rfl) _)
      (sq_nonneg _) (sq_nonneg _)) le_rfl) le_rfl)

/-- Exterior moments on the stopped law. The two constants do not depend on the protocol. -/
theorem moment {p : ℝ} (hp : 2 ≤ p) : ∃ ε > 0, ∃ C > 0,
    ∀ {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
      {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
      {Λ : Scale V} {τ : ℝ} {B : Column S V} {P : Panel B.site m J Λ ι} {I : Option (Set V)}
      {a : Record K → ℝ}, B.Meter P I τ a →
      strength Λ.v τ ≤ ε →
      let w := weight B.site m J Λ I
      let t := S.chance.tree
      t.moment p (B.peak w) ^ p + t.moment p (B.pulse w) ^ p ≤ C *
        (t.moment p (fun ξ => ‖B.path w 0 ξ‖) ^ p + 3 * t.moment p a ^ p) := by
  obtain ⟨A,hA,C,hC,h₀⟩ := Report.column_le hp
  refine ⟨A^2,by positivity,C,hC,?_⟩
  intro Ω V ι _ μ J K m T S _ _ _ Λ τ B P I a h hε w t
  have h₁ := h₀ K _ ι t.weight (B.noise w) (B.trail w) P.lo P.hi P.project
    (fun ξ => ‖B.path w 0 ξ‖) (B.peak w) a a a (fun ξ => (t.pos ξ).le)
    (B.difference w) (fun _ => norm_nonneg _) (B.peak_nonneg w) h.nonneg h.nonneg h.nonneg
    (B.peak_le w) h.trail h.pieces h.segment (h.push hε)
  have hp' : 0 < p := by linarith
  simp only [t.moment_rpow hp',Schatten.Tree.mean,abs_of_nonneg (B.peak_nonneg w _),
    pulse,Report.abs_variation_rpow,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (h.nonneg _)]
  refine h₁.trans_eq ?_
  simp only [mul_add,sum_add_distrib]
  ring

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
