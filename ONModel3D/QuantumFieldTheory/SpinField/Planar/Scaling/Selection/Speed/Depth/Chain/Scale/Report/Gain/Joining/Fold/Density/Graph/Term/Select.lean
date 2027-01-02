module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Mobile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Changing a signed observation loses a fixed additive allowance and a bounded factor in its logarithmic size. Zero masks need no allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}

open Real (exp)


variable {D : Budget P} {K H : Table.Map F.Tone → P → ℝ} {T U : Sample X P}

variable {D' : Budget Q} {f : Q → P} {m : Q → ℝ} {K₀ C B : ℝ}

structure Admissible (D : Budget P) (D' : Budget Q) (f : Q → P) (m : Q → ℝ) : Prop where
  index : Measurable f
  weight : Measurable m
  bounded : ∃ B ≥ (0:ℝ), ∀ p, |m p| ≤ B
  cost : ∃ K₀ : ℝ, ∃ C > (0:ℝ), ∀ p, m p ≠ 0 → D.cost (f p) ≤ K₀ + C * D'.cost p
  span : ∃ K₀ : ℝ, ∃ C ≥ (0:ℝ), ∀ p, m p ≠ 0 → D'.valid p →
    D.span (f p) ≤ K₀ + C * D'.span p
  valid : ∀ p, m p ≠ 0 → D'.valid p → D.valid (f p)

theorem Admissible.window (h : Admissible D D' f m) (hw : PositiveScale l w) (B : ℝ) :
    ∃ C : ℝ, ∀ᶠ s in l, ∀ p, m p ≠ 0 → D'.valid p → D'.span p ≤ B * Meet.window w s →
      D.span (f p) ≤ C * Meet.window w s := by
  obtain ⟨K,c,hc,hs⟩ := h.span
  refine ⟨|K| + c*B,?_⟩
  filter_upwards [hw.large] with s hs' p hp hv hd
  rw [add_mul,mul_assoc]
  exact (hs p hp hv).trans (add_le_add ((le_abs_self K).trans
    (le_mul_of_one_le_right (abs_nonneg _) hs')) (mul_le_mul_of_nonneg_left hd hc))

def charge (D : Budget P) (D' : Budget Q) (f : Q → P) (m : Q → ℝ) (ε η : ℝ) (p : Q) :=
  D'.fee ε p * m p / D.fee η (f p)

theorem charge_cancel (D : Budget P) (D' : Budget Q) (f : Q → P) (m : Q → ℝ)
    (ε η : ℝ) (p : Q) (x : ℝ) :
    charge D D' f m ε η p * (D.fee η (f p) * x) = D'.fee ε p * (m p * x) := by
  rw [charge,← mul_assoc,div_mul_cancel₀ _ (D.fee_pos _ _).ne',mul_assoc]

theorem Admissible.bound (h : Admissible D D' f m) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∃ B ≥ (0:ℝ), ∀ p, |charge D D' f m ε η p| ≤ B := by
  obtain ⟨K,c,hc,hg⟩ := h.cost
  obtain ⟨M,hM,hm⟩ := h.bounded
  let η := ε/c
  have hη : 0 < η := div_pos hε hc
  have he : η*c = ε := div_mul_cancel₀ _ hc.ne'
  refine ⟨η,hη,exp (η*K) * M,mul_nonneg (Real.exp_pos _).le hM,fun p => ?_⟩
  by_cases hp : m p = 0
  · rw [charge,hp,mul_zero,zero_div,abs_zero]
    exact mul_nonneg (Real.exp_pos _).le hM
  have hb : D'.fee ε p / D.fee η (f p) ≤ exp (η*K) := by
    rw [Budget.fee,Budget.fee,← Real.exp_sub,Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left (hg p hp) hη.le
    rw [mul_add,← mul_assoc,he] at hh
    linarith only [hh]
  rw [charge,abs_div,abs_mul,abs_of_pos (D'.fee_pos _ _),
    abs_of_pos (D.fee_pos _ _),mul_div_right_comm]
  exact mul_le_mul hb (hm p) (abs_nonneg _) (Real.exp_pos _).le

theorem Mobile.pull (h : Mobile l w v q D K T) (hw : PositiveScale l w)
    (ha : Admissible D D' f m) :
    Mobile l w v q D' (fun z p => m p * K z (f p))
      (fun s n x p => PowerSeries.C (m p) * T s n x (f p)) := by
  intro ε hε
  obtain ⟨η,hη,M,hM,hb⟩ := ha.bound hε
  obtain ⟨A,Z,W,hA,hZ,hm,hs,hr⟩ := h hη
  let L := Flow.pullback f ha.index (charge D D' f m ε η)
    (((D'.measurable_fee ε).mul ha.weight).div ((D.measurable_fee η).comp ha.index)) hM hb
  refine ⟨_,_,_,bounded_linear L hA,Line.linear L hZ,read_modulo L hw hm,?_,?_⟩
  · intro z p
    change charge D D' f m ε η p * W z (f p) = _
    rw [hs,charge_cancel]
  intro C
  obtain ⟨B,hB⟩ := ha.window hw C
  filter_upwards [hr B,hB] with s h₁ h₂ n i hi x p hp hd
  change charge D D' f m ε η p * A s i (fun _ => x) (f p) = _
  rw [PowerSeries.coeff_C_mul]
  by_cases hu : m p = 0
  · rw [charge,hu,mul_zero,zero_div,zero_mul,zero_mul,mul_zero]
  exact (congrArg (charge D D' f m ε η p * ·)
    (h₁ n i hi x _ (ha.valid p hu hp) (h₂ p hu hp hd))).trans
      (charge_cancel D D' f m ε η p _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
