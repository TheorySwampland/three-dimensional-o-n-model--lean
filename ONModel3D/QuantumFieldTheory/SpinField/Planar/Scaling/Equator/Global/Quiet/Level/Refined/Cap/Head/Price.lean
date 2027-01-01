module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Form
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Growth of one exterior term combines ordinary information
and three relative entropies. The constants need only be finite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Head

open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Cap.Local (Ladder rail)
open Refined.Form (exterior)
open Corner.Mix (reading)
open Belt (Paid gaps)
open Cap.Window (head)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {P Q R B : VonNeumannAlgebra H}
    {U : Motion H} {Ω x : H} {Y : H →L[ℂ] H} {s : ℝ}

theorem price (h : Rail.Budget B Ω Q.commutant P) (hp : P ≤ Q) (hq : Q ≤ B)
    (hΩ : ‖Ω‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → ∀ Y ∈ B.commutant, ‖Y‖ ≤ Real.exp s →
      ‖Y Ω‖ = 1 → FiniteInfo (Y Ω) P Q.commutant → |exterior P Q (Y Ω) Ω| ≤ C*s^31 := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C+4,by positivity,fun s hs Y hy hn hx hi => ?_⟩
  have ha : Apart Q.commutant P := anti hp
  have hm := hb s hs Y hy hn hx (hi.swap hx ha.symm)
  rw [mutual_swap hx ha] at hm
  have hu := mutual_nonneg hx P Q.commutant
  have h₁ := Blend.read_bound hΩ (anti (hp.trans hq) hy) hn hx
  have h₂ := Blend.read_bound hΩ (anti hq hy) hn hx
  have h₃ := Blend.read_bound hΩ (anti ((truncateRail_le Q P).trans hq) hy) hn hx
  have hv : s ≤ s^31 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hs (by decide : 1 ≤ (31:ℕ)))
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 30 ≤ (31:ℕ))) hC
  rw [exterior,Read.Mix.value_unit hx,abs_le]
  constructor <;> linarith only [hm,hu,h₁,h₂,h₃,hv,hw,hs]

variable [TopologicalSpace.SeparableSpace H]

theorem polynomial (w : Vacuum Ω) (l : Ladder P Q R Ω) (h : Paid Ω P Q R)
    (k : Rail.Prices P Q R Ω) (hl : R ≤ B) (hi : M ∅ ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ Blend.Polynomial B Ω (fun x => head P Q R M x Ω) C 31 := by
  obtain ⟨A,hA,ha⟩ := price (k.inner.mono (l.last.trans hl)) l.first (l.last.trans hl) w.unit
  obtain ⟨D,hD,hd⟩ := price (k.outer.mono hl) l.last hl w.unit
  obtain ⟨E,hE,he⟩ := price (k.full.mono hl) (l.first.trans l.last) hl w.unit
  refine ⟨A+D+E+|gaps Ω P Q R|+2,by positivity,fun s hs Y hy hn hx => ?_⟩
  have ht := l.paid w h ⟨Y,anti hl hy,rfl⟩ hx
  have h₁ := abs_le.mp (ha _ hs _ hy hn hx ht.left)
  have h₂ := abs_le.mp (hd _ hs _ hy hn hx ht.right)
  have h₃ := abs_le.mp (he _ hs _ hy hn hx (ht.left.mono hx le_rfl (anti l.last)))
  have h₄ := Blend.read_bound w.unit
    (anti (hi.trans (l.first.trans (l.last.trans hl))) hy) hn hx
  have h₅ := abs_le.mp (le_mul_of_one_le_right (abs_nonneg (gaps Ω P Q R)) (one_le_pow₀ (n := 31) hs))
  have hv : s ≤ s^31 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hs (by decide : 1 ≤ (31:ℕ)))
  dsimp only [Window.head]
  rw [rail,hx,one_pow,one_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,hv,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Head
end
