module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Ward
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The accuracy of a local stress representative can be fixed before
the contact radius goes to zero. Only the two prescribed exterior
correlations need to be read along a common subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Equator.Rigid (line)
open NonGaussian.Harmonic.Pair (axisPoint)
open Stress (position)
open Stress.Fixed.Gap.Visitor (unitShell)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

def Local (b : ℕ → Length.Band) (a z : ℕ → Spacing) (F : Entries) (r : ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ unitShell, ∀ i j,
    ∃ᶠ n in atTop, ∃ W : Ω → ℝ, Annular (b n) (innerRadius (a n) s) W C ∧
      |blowUp (pairTensor F r) 0 s i j u - weight (b n) (a n) (z n) W r| ≤ δ ∧
      |blowUp (pairTensor F 1) 0 s i j u - weight (b n) (a n) (z n) W 1| ≤ δ

private theorem compare {p q x y X Y δ ε : ℝ} (hx : |x-X| ≤ δ) (hy : |y-Y| ≤ δ)
    (h : |p*X-q*Y| < ε/2) (hδ : (|p|+|q|)*δ ≤ ε/2) :
    |p*x-q*y| ≤ ε := by
  calc
    _ = |p*X-q*Y + (p*(x-X) - q*(y-Y))| := by congr 1; ring
    _ ≤ |p*X-q*Y| + (|p| * δ + |q| * δ) := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans ?_))
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    _ ≤ _ := by linarith only [h,hδ]

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {F : Entries} {r : ℝ}

/-- Uniform single-point contact on the full real shell, for the same
realization at both fixed exterior distances. -/
theorem Local.same (h : Local b a z F r) (hS : IsRawField S)
    (hw : Realization S b a z P) (hr : 0 < r) : sameGerm P F r 0 0 := by
  intro ε hε
  let M := |line P 1| + |line P r|
  have hm : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let δ := (ε/2)/(M+1)
  have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
  have hcost : M*δ ≤ ε/2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ _ (by positivity : M+1 ≠ 0))
  obtain ⟨C,hC,hlocal⟩ := h δ hδ
  by_contra hbad
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hfail⟩ := exists_seq_forall_of_frequently
    (((not_eventually.mp hbad).and_eventually hlocal).and_eventually hpos)
  have hs' (n : ℕ) : 0 < s n := (hfail n).2
  have hf (n : ℕ) : ∃ u ∈ unitShell, ∃ i j,
      ε < |line P 1 * blowUp (pairTensor F r) 0 (s n) i j u -
        line P r * blowUp (pairTensor F 1) 0 (s n) i j u| := by
    have ht := (hfail n).1.1
    push Not at ht
    exact ht
  choose u hu i j hf using hf
  have hchoice (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ (a m).val / s n ≤ s n ∧
      ∃ W : Ω → ℝ, Annular (b m) (innerRadius (a m) (s n)) W C ∧
        |blowUp (pairTensor F r) 0 (s n) (i n) (j n) (u n) -
          weight (b m) (a m) (z m) W r| ≤ δ ∧
        |blowUp (pairTensor F 1) 0 (s n) (i n) (j n) (u n) -
          weight (b m) (a m) (z m) W 1| ≤ δ := by
    have hc := (hfail n).1.2 (u n) (hu n) (i n) (j n)
    have hmesh := hw.fine.div_const (s n)
    rw [zero_div] at hmesh
    obtain ⟨m,h₁,h₂,h₃⟩ := (hc.and_eventually
      ((eventually_ge_atTop n).and (hmesh.eventually_le_const (hs' n)))).exists
    exact ⟨m,h₂,h₃,h₁⟩
  choose m hm hmesh W hW hr' h1' using hchoice
  have ht : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have h0 := (tendsto_nhdsWithin_iff.mp hs).1
  have ha : Tendsto (fun n => ((a ∘ m) n).val / s n) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (a (m n)).property.le (hs' n).le) hmesh h0
  obtain ⟨_,hk,hpos'⟩ := innerRadius_limit hs' h0 ha
  have hp := Infrared.Transit.Grid.subsequence hw ht
  have hlim := annular_limit hp hS hr hC hk hpos' (W := W) (Eventually.of_forall hW)
  have hb := hlim.abs
  rw [abs_zero] at hb
  obtain ⟨n,hn⟩ := (hb.eventually_lt_const (half_pos hε)).exists
  exact (hf n).not_ge (compare (hr' n) (h1' n) hn hcost)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
