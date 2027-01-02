module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Fix the overlap precision before the price on the discarded layers. The depth can then meet the requested precision, for both kinds of integrals on every ready word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open Critical Network MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Ready)
open Contact (Words)
open Survey (Index)
open Real (exp)
open scoped Topology Classical symmDiff

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}
    {j : ℕ} {a v R r δ ε σ : ℝ} {x y z : Point 2} {i c : Site}

open Meet (PositiveScale depth window)
open Real (log)

variable {l : Filter ℕ} {w : ℕ → ℝ}

theorem rate (hw : PositiveScale l w) (A B : ℝ) (M : ℕ) :
    ∃ N : ℕ, ∀ᶠ s in l, A*exp (B*window w s)*w s^N ≤ w s^M/2 := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((M:ℝ)+B+1)
  refine ⟨N,?_⟩
  filter_upwards [hw.pos,hw.large,(Real.tendsto_exp_atTop.comp hw.window_top).eventually_ge_atTop
    (2*A*exp N)] with s hs h₁ h₂
  let W := window w s
  have hW : 1-W = log (w s) := by unfold W window; ring
  have he (k : ℕ) : w s^k = exp ((k:ℝ)*(1-W)) := by
    rw [hW,Real.exp_natCast_mul,Real.exp_log hs]
  rw [he N,he M,le_div_iff₀' two_pos]
  calc
    _ = 2*A*exp N * exp (B*W-(N:ℝ)*W) := by
      rw [show (N:ℝ)*(1-W) = N+(-(N:ℝ)*W) by ring,Real.exp_add,sub_eq_add_neg,
        neg_mul,Real.exp_add]
      ring
    _ ≤ exp W * exp (B*W-(N:ℝ)*W) :=
      mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hN (show 0 ≤ W from zero_le_one.trans h₁),
        Nat.cast_nonneg (α := ℝ) M]

theorem compare (F : Flow.Frame κ) (hw : PositiveScale l w) (hτ : b.unit.val ≤ 1)
    (hσ : 0 ≤ σ) (M : ℕ) :
    ∃ N : ℕ, ∀ C : ℝ, ∀ᶠ D in atTop, ∀ᶠ s in l,
      let j := depth w D s
      let a := (Signal.step F j).val
      let δ := exp (-σ*window w s)
      let R := exp (σ*window w s)
      let L := F.period^j * R
      let B := exp (C*window w s)
      ∀ t : F.Tone, ∀ u : Words t, ∀ ε : ℝ, Ready ε t j u →
      let p := Contact.marks b t j u
      Fits a (origin t) (Belt.main p δ L) (main b u δ R) (w s^N) B (w s^M) ∧
      ∀ i : Index p, Fits a 0 (Belt.side (p.get i).2.1 δ L)
        (side (scale b u (Target.numbering b j u i)) δ R) (w s^N) B (w s^M) := by
  obtain ⟨N,hN⟩ := rate hw Letter.Period.Magnetic.Recovery.Local.Grid.unit (3*σ) M
  refine ⟨N,fun C => ?_⟩
  obtain ⟨E,hE⟩ := rate hw 1 C M
  filter_upwards [result F hw hτ hσ E] with D hd
  filter_upwards [hd,hN,hE,hw.pos] with s hs hn he hp
  intro j a δ R L B t u ε hu p
  have hv := hs t u ε hu
  have hR : 0 < R := Real.exp_pos _
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have h₁ : Letter.Period.Magnetic.Recovery.Local.Grid.unit*R^3*w s^N ≤ w s^M/2 := by
    rwa [show 3*σ*window w s = (3:ℕ)*(σ*window w s) by push_cast; ring,
      Real.exp_natCast_mul] at hn
  rw [one_mul] at he
  have ha : 0 < a := (Signal.step F j).property
  constructor
  · refine fits ha (measurable_main ..) hR ?_ (pow_nonneg hp.le _) hB (pow_nonneg hp.le _)
      ((measure_mono fun _ h => Or.inl h).trans hv) h₁ he
    exact fun x hx => Metric.mem_closedBall.mpr ((dist_eq_norm ..).trans_le hx.1)
  intro i
  refine fits ha (measurable_side ..) hR ?_ (pow_nonneg hp.le _) hB (pow_nonneg hp.le _)
    ((measure_mono fun _ h => Or.inr (mem_iUnion.mpr ⟨i,h⟩)).trans hv) h₁ he
  exact fun x hx => Metric.mem_closedBall.mpr ((dist_zero_right x).trans_le hx.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end
