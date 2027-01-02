module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Duration.Rate
import Mathlib.Tactic.Positivity

/-! Uniformly move every diagram of logarithmic size and signed offset. The small terminal power includes the sum over the finite degree range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Critical Network Filter Reference PowerSeries WordJet
open Meet (PositiveScale depth window)
open Selection.Path Selection.Path.Series Meet.Resolvent
open Network.Flow (Frame Wide)
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {s k n j m : ℕ} {a : ℤ} {x : X} {l : Filter ℕ} {w : ℕ → ℝ}

open Reconcile.Projection (ShortRange)
open Actual.Ancestor.Shift.Scale (Bounded)
open Meet.Trajectory (layer)
open Network.Flow (Fit)
open Finset
variable {B G : ℝ} {J : ℕ → ℝ}

open Reconcile
open Meet.Weight (threshold actual start)
open Meet (BoundedCoeff)
open Lag.Ordinary (argument)
open Magnetic.Word.Geometry (Ready)
open Contact (Words)
open Depth (move)
variable [FiniteDimensional ℝ X] {D η μ ε : ℝ} {b : Book κ} {t : F.Tone}
    {V : ℕ → ℕ → List Signal.Mark → X → Direction} {i : ℤ}

theorem windowed (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hu : Depth.Uniform l w 4) (hn : ∀ n, 0 ≤ w n)
    (hr : Meet.Trajectory.Growth l (fun s => layer (R s)))
    (B : ℝ) (k M L : ℕ) (hD : 1 ≤ D) (hη : 0 < η) (hμ : 0 < μ)
    {P : ℕ → Prop} (hP : ∀ᶠ s in l, P s) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ s in l, ∀ i : ℤ, |(i:ℝ)| ≤ B*window w s →
      ∀ z : ℝ, z ≤ B*window w s →
      let j := depth w d s
      let j' := Duration.offset j i
      Duration.Interval w J s j i D z ∧ L ≤ j' ∧ P (move i s) ∧
        Rebase.price (argument R s i) k ≤ exp (η*j') ∧
        ((k:ℝ)+1) * (2*exp (-μ*j')) ≤ w s^M := by
  have hh := Ratio.short hw B
  filter_upwards [Duration.window hw hJ hu hn hh ⌈B⌉₊ hD,
    Duration.rate hw hr k (M+1) hη hμ,eventually_ge_atTop 1] with d hd ht hd₁
  have hp : 0 < ((k:ℝ)+1)⁻¹ := by positivity
  filter_upwards [hd,ht,Duration.late hw d hd₁ L,hh.move hw hJ hP,hw.large,
    hw.zero.eventually_le_const hp] with s hs he hl hv h₁ h₂ i hi z hz j j'
  have hx := Ratio.within h₁ hi
  have hy := hs _ hx z (hz.trans (mul_le_mul_of_nonneg_right
    (Nat.le_ceil _) (zero_le_one.trans h₁)))
  obtain ⟨hp',hμ'⟩ := he i j' hy.short hy.left
  refine ⟨hy,hl _ hy.left,hv _ hx,hp',?_⟩
  refine (mul_le_mul_of_nonneg_left hμ' (by positivity)).trans ?_
  rw [pow_succ,mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg (hn s) _)
    ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity)))

theorem sum_bound {f g : Direction} {c r : ℝ} (hc : ((k:ℝ)+1)*c ≤ r)
    (h : ∀ q ≤ k, |coeff q f-coeff q g| ≤ c) : testNorm k 1 (f-g) ≤ r := by
  rw [Screen.norm_sum]
  refine le_trans (b := ∑ _q ∈ range (k+1), c) (sum_le_sum fun q hq => ?_) ?_
  · rw [map_sub]
    exact h _ (mem_range_succ_iff.mp hq)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
