module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Radius
import Mathlib.Tactic.Positivity

/-! Clip the posterior at half the panel before testing the same signed realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Actual.Jet (Fields Laws Solvers layers point)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Real (exp exp_pos add_one_le_exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {g l : Filter ℕ} {R S j : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {a : ℕ → ℝ}

open Asymptotics WordJet
open Meet (window PositiveScale)
open Shift.Scale (Bounded Rapid panel radius factor)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Advance.Forward (span enough decays growth central_discount)
open Advance (panel_read)
open Actual.Update.Ring (Step)
open PowerSeries (coeff)
open scoped Topology

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (hp : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R s:ℝ))
    (hS : ∀ U : ℕ, ∀ᶠ s in l, radius a U s ≤ S s)
    {M B : ℕ} {E : ℝ}

include b hp ht ha hr in
theorem clipped_at (k r : ℕ) (hr' : 0 < r) :
    ∃ t P : ℕ, 2 ≤ t ∧ ∀ M : ℕ, 1 ≤ M → ∃ D₀ ≥ (0:ℝ),
    ∀ E ≥ (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ {n : ℕ}
      (hn : n ≤ panel a M s/2), P*(1+n) ≤ panel a M s/2 →
      ∀ g : Word A n → Direction,
      Posterior.Envelope (q s (R s)) k t (exp (window a s)) g →
      Posterior.Clip (q s (R s+1)) k r (factor a D₀ s) (tolerance a E s)
        (Nat.div_le_self (panel a M s) 2)
        (Posterior.reverse hκ hq hc Y F s x (R s)
          (hn.trans (Nat.div_le_self _ _)) g) := by
  obtain ⟨t,d,P,ht₀,c,hc₀,h⟩ := Posterior.clipped b hp ht k r hr'
  obtain ⟨C,hC,h⟩ := h 1 one_pos
  refine ⟨t,P,ht₀,fun M hM => ?_⟩
  have hx : Bounded l a (fun s => exp (window a s)) := by
    simpa only [one_mul] using Shift.Scale.positive l a zero_le_one
  have he := decays (j := id) ha hr hM
    (f := fun s => panel a M s/2) (fun _ => min_le_right ..) hc₀
  have hh := ((Shift.Scale.constant ha hC.le).times he).mul hx
  obtain ⟨D₀,hD₀,hp'⟩ := (growth ha hC (Shift.Scale.panel_bound ha M) d).mul hx
  refine ⟨D₀,hD₀,fun E hE => ?_⟩
  filter_upwards [h,room_time ha hr hM,hh E hE,hp'] with s hs₁ hs₂ hs₃ hs₄ x hx n hn hP g hg
  have h₀ := hs₁ x hx (R s) (by omega) hn (Nat.div_le_self _ 2) hP (exp_pos _).le hg
  rw [central_discount,mul_one] at h₀
  have hn' := hn.trans (Nat.div_le_self _ 2)
  exact h₀.mono ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (Nat.cast_le.mpr hn')) _) hC.le) (exp_pos _).le).trans hs₄.2) hs₃.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
