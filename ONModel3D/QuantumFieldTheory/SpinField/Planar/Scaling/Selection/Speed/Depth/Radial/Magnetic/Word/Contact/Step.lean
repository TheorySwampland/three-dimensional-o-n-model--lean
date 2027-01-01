module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Priced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine

/-! The four changes of a single ring comparison pay a common
per-letter cost for the entire finite-order truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready scene)
open Filter Finset WordJet PowerSeries Real Reference
open Meet.Mixing (mean)
open Survey (allowance)
open Profile (base)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Type} [Fintype A] [MeasurableSpace A]
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {a j k s : ℕ} {B L ε c C : ℝ}
    {R : ℕ → F.Tone → ℝ}
    {K : Channel a A} {Y : ℕ → Signal.Mark → ℕ × Finset Site}
    {m : Fin 2 → A → ℝ} {q : ℕ → ℤ → Letters A}
    {U : ℤ → Expansion ℕ A X}
    {r : Realization b t}

local notation "T" => fun j => Survey.panel K (Y j) m
local notation "G" => Profile.sample T U
local notation "Q" => q s (-(j:ℤ))


def Aligned (k j n : ℕ) (B c : ℝ) (f g : Direction) :=
  ∀ i ∈ range (k+1), ∃ u : Refine.Step,
    u.legs.card = n ∧ u.Valid i j B c ∧ coeff i f = u.left i ∧ coeff i g = u.right i

def budget (k : ℕ) (B : ℝ) := 4 * ((k:ℝ)+1) * B

theorem budget_lower (k : ℕ) (hB : 1 ≤ B) : 4*B ≤ budget k B := by
  unfold budget
  nlinarith [mul_nonneg (Nat.cast_nonneg k) (zero_le_one.trans hB)]

theorem Aligned.bound {f g : Direction} {n : ℕ} (h : Aligned k j n B c f g) (hB : 1 ≤ B) :
    testNorm k 1 (f-g) ≤ exp (-(4*(c/2))*j) * budget k B^(n+1) := by
  have ha := budget_lower k hB
  simp only [testNorm,radius_eq,realNorm_eq,map_sub,abs_one,one_pow,mul_one]
  have hh (i : ℕ) (hi : i ∈ range (k+1)) :
      |coeff i f - coeff i g| ≤ 4 * (4*B)^n * exp (-(2*c)*j) := by
    obtain ⟨u,hl,hv,hf,hg⟩ := h i hi
    rw [hf,hg,← hl]
    exact hv.bound
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range,pow_succ,show 4*(c/2) = 2*c by ring]
  push_cast
  have he : ((k:ℝ)+1)*4 ≤ budget k B := by
    unfold budget
    nlinarith [mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg k)]
  calc
    _ = exp (-(2*c)*j) * ((4*B)^n * (((k:ℝ)+1)*4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_left₀ (by linarith) ha _) he (by positivity)
      (pow_nonneg (by linarith) _)) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
