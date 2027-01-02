module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the order induction at the largest radius. Smaller live radii are covered within the same physical table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset Network Critical
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}
    {K j k h i n : ℕ} {a δ P C : ℝ}
variable (Y : Field κ)

def Dropped (F : Flow.Frame κ) (K k : ℕ) (a : ℝ) (j i : ℕ) : Prop :=
  ∀ c h, h ≤ k →
    |Y j i c h - Y (j-1) i c h| ≤ (10*slack a + 8*slack a*peak Y F K k a j)*level a j h

variable {Y} {Ω C₀ : Type} [Fintype Ω] [Fintype C₀]
    {S : C₀ → Relay.System Ω κ} {B R : ℝ} {X : C₀ → Ω → WordJet.Direction}

theorem Cut.paid (hc : Cut F K j i n) (ha : 0 < a)
    (hm : Ledger S B R X (Y j) (Y (j-1)) (rung F i n) j k a) (hh : h ≤ k) :
    ‖band S B R X n h‖ ≤ 2*(peak Y F K k a j+1)*level a j h :=
  hm.paid ha (peak_nonneg Y F K k a j) (fun q c _ hd =>
    peak_bound Y (hc.active q) c hd a) hh

theorem Cut.dropped (hc : Cut F K j i n) (ha : 0 < a)
    (hm : Ledger S B R X (Y j) (Y (j-1)) (rung F i n) j k a) :
    Dropped Y F K k a j i := by
  intro c d hd
  have he := hm.drop ha (peak_nonneg Y F K k a j) (fun q c _ ht =>
    peak_bound Y (hc.active q) c ht a) (Fin.last n) c hd
  rwa [last] at he

theorem stage (ha : 0 < a) (hj : 2 ≤ j)
    (hs : ∀ i, Live F K j i → (Axis.scale F i j).val < F.period*(j:ℝ)^K →
      ∀ c h, h ≤ k → |Y j i c h| ≤ slack a * exp (a*j))
    (ht : ∀ i, F.period*(j:ℝ)^K ≤ (Axis.scale F i j).val →
      ∀ n, Cut F K j i n → Dropped Y F K k a j i) :
    Step Y F K k a j := by
  intro i hi c d hd
  have h₀ := peak_nonneg Y F K k a (j-1)
  have h₁ := peak_nonneg Y F K k a j
  have h₂ := slack_pos ha
  rcases lt_or_ge (Axis.scale F i j).val (F.period*(j:ℝ)^K) with hv | hv
  · refine (hs i hi hv c d hd).trans (mul_le_mul ?_ (level_ge ha.le j d)
      (Real.exp_pos _).le (by positivity))
    linarith only [h₂,mul_nonneg (Real.exp_pos (-a)).le h₀,mul_nonneg h₂.le h₁]
  obtain ⟨n,hn⟩ := covered (by omega) hi
  have h₃ := ht i hv n hn c d hd
  have h₄ := (peak_bound Y (parent hj hv) c hd a).trans
    (mul_le_mul_of_nonneg_left (earlier ha.le (by omega) d) h₀)
  have h₅ := abs_sub_le (Y j i c d) (Y (j-1) i c d) 0
  rw [sub_zero,sub_zero] at h₅
  linarith only [h₃,h₄,h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
