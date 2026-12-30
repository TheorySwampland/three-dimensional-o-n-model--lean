module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Survey.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Survey.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Degrade.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a report made from the tags, pay the transfer from
marks to the magnetic field only once. The separate finite grid cost
may be chosen after the maximum tower depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Survey

open MeasureTheory StatisticalMechanics NonGaussian
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Recovery.Layer.Match.Draw (Stable variation)
open Recovery.Layer.Band.Tree (combine grouped)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Piece (Row Heights Vector rule slope slope_pos rule_le read continuous_read)
open Recovery.Letter.Quantize (Plan)
open Recovery.Letter.Tag (Bits)
open Lookup.Single (Near)
open Carrier.Tier (coarse)
open UniqueCFT.Report (Law)
open Cell (Aligned order tags)
open Degrade (span Alphabet)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : State} {q r n l k : ℕ} {Δ m b ξ δ M : ℝ}
    {H A : Type} [Fintype A] [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {P : Sensor (A × Bits) 0 l} (T : Plan H (volume : Measure (Heights q)))

def price (q r : ℕ) (m ξ : ℝ) := 4*slope q r m * (Fintype.card (Row q r × Fin 2)*ξ)

def direct (r n : ℕ) (m Δ b : ℝ) (w : Word (A × Bits) n) : Law (Alphabet T r) :=
  rule T r m (tags q r Δ b n (fun d => (w d).2))

theorem Tracks.near (hν : IsFreeBoundaryState betaChi ν) (hm : 0 < m)
    (h : Tracks ν q r n Δ b ξ P) :
    Near (price q r m ξ) (coarse (grouped P n) (direct T r n m Δ b))
      (Draw.grid T ν 0 (combine n l) r m) := by
  intro π i hi
  obtain ⟨s,hs,hx⟩ := h
  let X (w : Word (A × Bits) n) := tags q r Δ b n (fun d => (w d).2)
  let R := read ν 0 (combine n l) q r i
  let Y (σ : Ω) := s • R σ
  let K := slope q r m
  have ht : Stable (rule T r m) K := ⟨(slope_pos _ _ hm).le,rule_le T hm⟩
  have hr : Continuous R := continuous_read ..
  have hy (j) : Integrable (fun σ => Y σ j) π.toMeasure :=
    (continuous_const.mul ((continuous_apply j).comp hr)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hd := (hr.norm.integrable_of_hasCompactSupport (μ := π.toMeasure)
    (.of_compactSpace _)).const_mul (K*(3*ξ))
  have he := mul_le_mul_of_nonneg_left (Draw.read_moment hν hi q r)
    (mul_nonneg ht.nonneg ((abs_nonneg _).trans hs))
  rw [← integral_const_mul] at he
  refine (ht.transfer (P := grouped P n) (Q := Draw.grid T ν 0 (combine n l) r m)
    (i := i) (X := X) (Y := Y) hy hd he ?_ (hx hi)).trans_eq ?_
  · intro σ
    refine (ht.bound (Y σ) (R σ)).trans ?_
    have hz : Y σ - R σ = (s-1) • R σ := by simp only [Y,sub_smul,one_smul]
    rw [norm_sub_rev,hz,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) ht.nonneg
  unfold price K
  ring

variable (hΔ : Δ < 3/4) (e : Recovery.Letter.Tag.Gain)

def stamped (r n k : ℕ) (m b : ℝ) (x : Word (A × Bits) (span n k)) : Law (Alphabet T r) :=
  Degrade.marked T (order q r) hΔ e m (tags q r Δ b n) k (fun d => (x d).2)

theorem measured (hν : IsFreeBoundaryState betaChi ν) (hm : 0 < m) (he : e.val ≤ δ)
    (hp : Degrade.Accurate T r m δ) (hM : 1 ≤ M) (hcell : Aligned q r n)
    (hf : ∀ w, 1 + ‖tags q r Δ b n w‖ ≤ M) (h : Tracks ν q r (span n k) Δ b ξ P) :
    Near (δ*(100^k*M) + price q r m ξ) (coarse (grouped P (span n k)) (stamped T hΔ e r n k m b))
      (Draw.grid T ν 0 (combine (span n k) l) r m) := by
  refine triangle ?_ (h.near T hν hm)
  intro π i _
  refine (integral_mono_of_nonneg
    (.of_forall fun σ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (integrable_const (δ*(100^k*M))) ?_).trans_eq ?_
  · refine .of_forall fun σ => (compare _ _ _).trans (Law.mean_le _ fun x => ?_)
    have hx := (Degrade.marked_good (order q r) hΔ hm he hp hM (tags q r Δ b n) hf k
      (fun d => (x d).2)).2
    rw [Cell.tag_signal hcell] at hx
    exact hx
  rw [integral_const,probReal_univ,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Survey
end
