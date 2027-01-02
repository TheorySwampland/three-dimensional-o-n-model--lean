module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Band.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two information terms involving the empty region vanish.
The remaining one is uniformly bounded even after preparation,
so the terminal head has a scale-independent polynomial estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Band

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}
    {P Q R B : VonNeumannAlgebra H} {I E O T V : Set ℂ}
    {c : ℂ} {s r i o : ℝ}
open Belt (gaps Paid)
open Cap.Window (head)
open UniqueCFT.Modular (Cyclic)
variable {Y : H →L[ℂ] H} {C : ℝ} [TopologicalSpace.SeparableSpace H]

theorem Budget.middle (k : Budget R Ω R.commutant Q C) (w : Vacuum Ω)
    (l : Local.Ladder P Q R Ω) (d : Apart P P) (h : Paid Ω P Q R) (hs : 1 ≤ s)
    (hy : Y ∈ R.commutant) (hn : ‖Y‖ ≤ Real.exp s) (hx : ‖Y Ω‖ = 1) :
    gaps (Y Ω) P Q R ∈ Icc (0 : ℝ) (C * s^30) := by
  have t := l.paid w h ⟨Y,hy,rfl⟩ hx
  have h₁ : Apart P Q.commutant := (show Apart Q.commutant P from anti l.first).symm
  have h₂ : Apart P R.commutant := (show Apart R.commutant P from anti (l.first.trans l.last)).symm
  have h₃ : Apart Q R.commutant := (show Apart R.commutant Q from anti l.last).symm
  rw [gaps,Parity.empty_information hx l.core d h₁ t.left,
    Parity.empty_information hx l.core d h₂ (t.left.mono hx le_rfl (anti l.last)),
    zero_add,sub_zero,mutual_swap hx h₃]
  exact ⟨mutual_nonneg hx _ _,k s hs _ hy hn hx⟩

theorem Budget.polynomial (k : Budget R Ω R.commutant Q C) (w : Vacuum Ω)
    (l : Local.Ladder (M ∅) Q R Ω) (d : Apart (M ∅) (M ∅)) (h : Paid Ω (M ∅) Q R)
    (hl : R ≤ B) : Blend.Polynomial B Ω (fun x => head (M ∅) Q R M x Ω) (C+12) 30 := by
  intro a ha Z hz hn hx
  have hy := anti hl hz
  have ht := k.middle w l d h ha hy hn hx
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (w.unit.trans_ne one_ne_zero)⟩
  have hu : ‖(1 : H →L[ℂ] H)‖ ≤ Real.exp a := by
    rw [CStarRing.norm_one]
    exact Real.one_le_exp (zero_le_one.trans ha)
  have hv := k.middle w l d h ha (one_mem _) hu (by simpa using w.unit)
  rw [one_apply_eq_self] at hv
  have h₁ := Blend.read_bound w.unit (anti l.last hy) hn hx
  have h₂ := Blend.read_bound w.unit (anti ((truncateRail_le Q (M ∅)).trans l.last) hy) hn hx
  have h₃ := Blend.read_bound w.unit (anti (truncateRail_le R Q) hy) hn hx
  have h₄ := Blend.read_bound w.unit (anti (truncateRail_le R (M ∅)) hy) hn hx
  have h₅ := Blend.read_bound w.unit (anti (l.first.trans l.last) hy) hn hx
  have h₆ : a ≤ a^30 := by
    simpa only [pow_one] using (pow_le_pow_right₀ ha (by decide : 1 ≤ (30:ℕ)))
  dsimp only [head]
  rw [Local.rail_eq hx rfl rfl rfl,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,ht.1,ht.2,hv.1,hv.2,ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Band
end
