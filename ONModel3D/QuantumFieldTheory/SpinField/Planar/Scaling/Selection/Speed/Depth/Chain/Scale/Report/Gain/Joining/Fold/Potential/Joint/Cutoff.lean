module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use independent cutoffs for the child sum and the next potential while retaining a single posterior. -/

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
open Posterior (crop)
open Center (corrected)
open Cell (value predicted)

def Fits (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (hc : Meet.Mixing.Interior K) (Y V : Fields X q)
    (s : ℕ) (x : X) (i k z r : ℕ) {N u v : ℕ} (hu : u ≤ N) (hv : v ≤ N)
    (B E : ℝ) : Prop :=
  Posterior.Envelope (q s i) k z B (Cell.block hκ hq V s x i m u) ∧
  Posterior.Envelope (q s i) k (2*(2*r)) E
    (Cell.block hκ hq V s x i m N - crop (Update.Ring.combine_mono m hu) (Cell.block hκ hq V s x i m u)) ∧
  Posterior.Envelope (q s (i+1)) k r E
    (value hκ hq V s x (i+1) N - crop hv (value hκ hq V s x (i+1) v)) ∧
  ∃ w : Direction, Posterior.Envelope (q s (i+1)) k r E
    (fun x₀ => predicted hκ hq hc Y V s x i N x₀ - (value hκ hq V s x (i+1) N x₀ + w))

include ha hr in
theorem cut_price {C d : ℝ} (hC : 0 < C) (hd : 0 < d) (E : ℝ) :
    ∀ᶠ s in l, ∀ i : ℕ, (((i:ℤ)-R s).natAbs:ℝ) ≤ 1 →
      ∀ N : ℕ, window a s^2 ≤ N →
        C*discount 1 (i-R s)*exp (-(d*N)) ≤ tolerance a E s := by
  filter_upwards [ha.large,Cell.shrink ha.window_top hr 1 E hd one_pos hC]
    with s hs he i hi N hN
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) hC.le).trans
    (he i (hi.trans (by rw [one_mul]; exact hs)) N hN)

variable (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)
    (he : Screen ν η)

set_option maxHeartbeats 1600000 in
include b ht ha hr h he in
theorem cutoffs (k z r : ℕ) (hr₀ : 2 ≤ r) (hz : 2*(2*(2*(2*r))) ≤ z) (E : ℝ) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ {N u v : ℕ} (hu : u ≤ N) (hv : v ≤ N),
      window a s^2 ≤ u → window a s^2 ≤ v →
      Fits hκ hq hc Y (corrected hκ hq F V) s x (R s) k z r hu hv
        (exp (window a s)) (tolerance a E s) := by
  obtain ⟨d,hd,hb⟩ := Cell.bundle b h k z (by omega)
  obtain ⟨C,hC,hb⟩ := hb 1 one_pos
  obtain ⟨c,hc₀,D₀,hD₀,hv₀⟩ := value_tail b h k r hr₀
  filter_upwards [hb,hv₀,Cell.projected b h he ht ha.window_top hr 0 E k r hr₀,
    cut_price ha hr hC hd E,cut_price ha hr hD₀ hc₀ E,
    room_time ha hr (M := 1) le_rfl,ha.window_top.eventually_ge_atTop C]
    with s h₀ h₁ h₂ h₃ h₄ hs₀ hC' x hx N u v hu hv hU hV
  have hB := h₀ x hx (R s) (by omega) u
  have hf : ((((R s:ℤ)-R s).natAbs:ℝ)) ≤ 1 := by simp
  have hv' : (((((R s+1:ℕ):ℤ)-R s).natAbs:ℝ)) ≤ 1 := by simp
  have hprice : C*discount 1 ((R s:ℤ)-R s) ≤ exp (window a s) := by
    rw [central_discount,mul_one]
    linarith only [hC',add_one_le_exp (window a s)]
  obtain ⟨w,hw⟩ := h₂ x hx (R s) (by simp)
  exact ⟨hB.2.1.mono le_rfl (by omega) hprice,
    (hB.2.2 N hu).mono le_rfl (by omega) (h₃ _ hf u hU),
    (h₁ x hx (R s+1) (by omega) hv).mono le_rfl (by omega) (h₄ _ hv' v hV),
    w,(hw N (hU.trans (Nat.cast_le.mpr hu))).mono le_rfl (by omega) le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
