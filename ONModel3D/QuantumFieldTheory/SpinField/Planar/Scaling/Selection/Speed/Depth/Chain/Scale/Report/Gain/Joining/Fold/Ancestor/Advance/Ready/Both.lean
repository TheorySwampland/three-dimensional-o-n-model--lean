module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Unread
import Mathlib.Tactic.Positivity

/-! Uniform exterior readings for the two allowed starting times, retaining both error terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Ready

open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Marginal
open Update.Ring (Step)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Green (discount discount_one)
open scoped Classical

open Filter Finset MeasureTheory NonGaussian Reference
open WordJet WordJet.Refine WordJet.Shield
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Reading (positive)
open Meet.Taylor (table)
open Jet (Fields Laws Solvers layers)
open Word.Arm (Sampling)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)

variable (hν : IsFreeBoundaryState betaChi ν) (hp : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (ht' : ∀ᶠ s in l, ∀ i < 2*R s,
      Step ν hc (q s i) (q s (i+1)) (display hν).choose)

include b hν hp ht ht'


theorem both (k r : ℕ) (hr : 0 < r) :
    ∃ c > (0:ℝ), ∃ a : ℕ, ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∃ L : ℕ, ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ {t M z i n : ℕ}, z ≤ 1 → z+t ≤ R s → i < t → L ≤ M → n ≤ M →
      let j := R s+z+i
      let B := C*(1+(M:ℝ))^a*exp (γ*t)
      Sheet.Ready hc (positive (hq s j) hκ) (positive (hq s (j+1)) hκ)
        (fun d => layers hκ (hq s) (Y s x) d j)
        (fun d => layers hκ (hq s) (Y s x) d (j+1))
        (Exterior.read (box (n/4)) : Word A M → _) k r (B*(exp (-(c*t))+exp (-(c*M)))) B := by
  obtain ⟨c,hc',a,ha⟩ := Marginal.Series.result b hν hp ht ht' k r hr
  refine ⟨c,hc',a,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := ha γ hγ
  obtain ⟨L,hL⟩ := exists_nat_gt C
  refine ⟨max 1 C,le_max_left ..,L,?_⟩
  filter_upwards [h] with s hv x hx t M z i n hz hR hi hM hn
  have hCM : C ≤ (M:ℝ) := hL.le.trans (Nat.cast_le.mpr hM)
  have hd : Correction.Reveals (Exterior.read (box (n/4)) : Word A M → _) :=
    reveals (Nat.div_le_div_right hn)
  have h₁ := hv x hx (R s+z+i) (by omega) (by omega) hCM hd
  have h₂ : discount γ ((↑(R s+z+i):ℤ)-R s) ≤ exp (γ*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by omega : ((↑(R s+z+i):ℤ)-R s).natAbs ≤ t)) hγ.le)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C*(1+(M:ℝ))^a)
  have hb := h₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right 1 C) (by positivity)) (Real.exp_pos _).le)
  have he : exp (-(c*R s)) ≤ exp (-(c*t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by omega : t ≤ R s)) hc'.le))
  exact Sheet.Ready.mono _ _ _ h₁
    (mul_le_mul hb (add_le_add he le_rfl) (by positivity) (by positivity)) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Ready
end
