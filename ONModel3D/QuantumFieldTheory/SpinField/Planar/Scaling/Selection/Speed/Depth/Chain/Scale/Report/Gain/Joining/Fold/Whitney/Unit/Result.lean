module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Unit.Two
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Room
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Recenter a single inverse reference at its full physical distance, on the same logarithmic depth at two visits. No lower bound on individual observed atoms is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Meet.Mixing (mean)
open Meet (PositiveScale depth window lower_depth)
open Relay.Positive (Range Estimate divisor cash)
open Asymptotics
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m s j k L n : ℕ} {ξ H M Z α a W : ℝ}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X} {q : ℕ → ℤ → Letters A}
    {l : Filter ℕ} {N : ℕ → ℕ} {P w : ℕ → ℝ} {d : ℕ → X} {x x' : X}
    {p : Read.Budget k}

variable [Nonempty A]
open Meet.Weight (Room)
open Whitney.Unit (cap cap_pos Quote)

theorem unit_decay (hw : PositiveScale l w) {M D : ℕ} (hD : 1 ≤ D) :
    ∀ᶠ s in l, exp (-((M:ℝ)+1)*depth w D s) ≤ w s^M := by
  filter_upwards [hw.pos,hw.large] with s hs hl
  have h₀ := (le_mul_of_one_le_left (zero_le_one.trans hl) (Nat.one_le_cast (α := ℝ) |>.mpr hD)).trans (lower_depth w D s)
  have h₁ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) M)
  rw [show w s^M = exp (M*log (w s)) by rw [exp_natCast_mul,exp_log hs],exp_le_exp]
  unfold window at h₁
  linarith only [h₁,Nat.cast_nonneg (α := ℝ) M,Nat.cast_nonneg (α := ℝ) (depth w D s)]

set_option maxHeartbeats 2400000 in
theorem divisors (hw : PositiveScale l w) (ht : Tendsto (· + 1) l l) (hd : d =O[l] w)
    (h₀ : Room l w P N) (h₁ : Room l w (P ∘ (· + 1)) (N ∘ (· + 1)))
    (hs : Sparse l w d K U) (ha : Growth ν ξ H) (hm : 1 < width m)
    (hc : Meet.Mixing.Interior K) (hp : Production l N K U)
    (hb : ∀ s t, Baseline U s t) (hco : ∀ s t, Consistent U s t)
    (he : ∀ s t S, Profile.base ∘ Profile.test U s t (S := S) = mean (q s t) S)
    (hq : Quote ν mark q U l N m) :
    ∀ D ≥ 1, ∀ R : ℕ, ∀ C₀ > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∀ᶠ s in l,
      let j := depth w D s
      ∀ n, Range m j n → ∀ y, ‖y‖ ≤ C₀*w s →
      |(∑ i ∈ range (k+1), coeff i (divisor mark U s (-(j:ℤ)) (d s+y) n)) -
        (∑ i ∈ range (k+1), coeff i (divisor mark U (s+1) (-(j:ℤ)) y n))| ≤ w s^R := by
  obtain ⟨M,hM,hh⟩ := hq
  obtain ⟨Z,hZ,hz⟩ := Expense.marker_bound mark
  intro D hD R C₀ hC₀
  have hR : 0 < (R:ℝ)+1 := by positivity
  have htop := Read.depth_top hw hD
  let a := Read.slope D
  have hₐ : 0 < a := Read.slope_pos D
  let c := Read.precision ((R:ℝ)+1) (cap m H M)
  have hₚ : 0 < c := Read.precision_pos hR (cap_pos ..)
  filter_upwards [Read.late hₐ hR (cap_pos m H M) hZ le_rfl,
    Mark.sparse hw hs D hC₀ (add_pos hₚ zero_lt_one)] with k hbudget hshift
  obtain ⟨d₁,hcost⟩ := Mark.late_rect (hh k a hₐ)
  obtain ⟨d₂,hstab⟩ := Mark.late_rect
    (hp.stable (Layout.budget m 1) k hₐ (by norm_num : (0:ℝ) < 1/2) c)
  filter_upwards [h₀.interior D,h₁.interior D,htop.eventually_ge_atTop d₁,
    htop.eventually_ge_atTop d₂,htop.eventually hbudget,hshift,
    hcost,ht.eventually hcost,hstab,ht.eventually hstab,
    htop.eventually (Relay.Positive.record hm hc),Read.transport hw hd D C₀,
    unit_decay (M := R) hw hD] with s hN hN' hlow hlow' hr hs₀ h₃ h₄ h₅ h₆ hrecord hmove hdecay
  intro j n hn y hy
  obtain ⟨p,hpay⟩ := hr
  obtain ⟨x,x',hx,hx',hu,hu'⟩ := hmove k y hy
  rw [← hpay.argument] at hu hu'
  have hh₀ := hrecord n hn
  obtain ⟨L,hL,hread⟩ := h₃ j (mem_Icc.mpr ⟨hlow,hN⟩)
  obtain ⟨L',hL',hread'⟩ := h₄ j (mem_Icc.mpr ⟨hlow,hN'⟩)
  have hf := Unit.compare ha hM hL hL' hn hz hh₀ hb hco he (hread x hx n hn) (hread' x' hx' n hn)
    hpay (h₅ j (mem_Icc.mpr ⟨hlow',hN⟩) _ x hx _ hh₀.sites)
    (h₆ j (mem_Icc.mpr ⟨hlow',hN'⟩) _ x' hx' _ hh₀.sites)
    (hs₀ y hy p x x' hu hu')
  unfold divisor at hf
  rw [Read.shifted (Lag.reciprocal_graded (Profile.test_graded U s _ _)),
    Read.shifted (Lag.reciprocal_graded (Profile.test_graded U (s+1) _ _)),hu,hu'] at hf
  exact hf.trans hdecay

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
