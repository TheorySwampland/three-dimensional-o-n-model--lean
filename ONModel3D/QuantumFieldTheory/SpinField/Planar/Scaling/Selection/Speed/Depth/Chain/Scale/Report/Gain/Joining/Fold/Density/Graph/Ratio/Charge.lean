module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Weight
import Mathlib.Tactic.Positivity

/-! Bound the observed gauge coordinates for every signed offset in the window, using the growth of the same trajectory and the bounded table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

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

def reach (w : ℕ → ℝ) (B : ℝ) := depth w ⌈B⌉₊

theorem short (hw : PositiveScale l w) (B : ℝ) : ShortRange l w (reach w B) := by
  simpa only [reach,Nat.mul_one,Nat.add_zero] using Reconcile.Projection.short_range hw ⌈B⌉₊ 1 0

theorem within (hs : 1 ≤ window w s) (ha : |(a:ℝ)| ≤ B*window w s) : a.natAbs ≤ reach w B s := by
  refine Nat.cast_le (α:=ℝ) |>.mp ?_
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at ha
  exact ha.trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil _) (zero_le_one.trans hs)).trans
    (Meet.lower_depth w _ _))

theorem table_bound (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hR : Meet.Trajectory.Growth l (fun s => layer (R s))) (hp : Meet.BoundedCoeff l p)
    (k : ℕ) (B : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s →
      ∀ i ≤ k, ‖Lag.Clock.signed R p a s i‖ ≤ C * exp (reach w B s) := by
  choose c hc h using fun i =>
    ((Lag.Ordinary.argument_growth hR).comp (Lag.Ordinary.past_growth hw hJ hp)) i 1 one_pos
  refine ⟨∑ i ∈ range (k+1), c i,sum_nonneg fun i _ => hc i,?_⟩
  filter_upwards [hw.large,(short hw B).inside hw hJ,(eventually_all_finset (range (k+1))).mpr
    (fun i _ => h i)] with s hs h₀ h₁ a ha i hi
  have he := within hs ha
  have hd : (a.natAbs:ℝ) ≤ reach w B s := Nat.cast_le.mpr he
  have hh := hd.trans h₀
  have hm := mem_range_succ_iff.mpr hi
  have ht : ‖Lag.Clock.signed R p a s i‖ ≤ c i * exp a.natAbs := by
    simpa only [Lag.Clock.signed,Lag.Ordinary.past,ite_eq_left hh,Meet.Green.discount,one_mul]
      using h₁ i hm a
  exact ht.trans (mul_le_mul (single_le_sum (f := c) (fun i _ => hc i) hm)
    (Real.exp_le_exp.mpr hd) (Real.exp_pos _).le (sum_nonneg fun i _ => hc i))

theorem charge (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hR : Meet.Trajectory.Growth l (fun s => layer (R s))) (h : Meet.BoundedCoeff l p)
    (hf : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z) (o : F.Tables) (u : Wide)
    (m k : ℕ) (i : Fin 2) (B : ℝ) :
    ∃ G ≥ (0:ℝ), ∀ᶠ s in l, ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s →
      ∀ x : X, ‖x‖ ≤ 1 → ∀ n ≥ k,
        testNorm k 1 (Read.word o u R p s n x a (F.gaugePair m i)) ≤ exp (G*window w s) := by
  obtain ⟨C,hC,h₀⟩ := table_bound hw hJ hR h k B
  let L := |Layer.load F u.val (tone hf hp m i)|
  have hL : 0 ≤ L := abs_nonneg _
  obtain ⟨G,hG,h₁⟩ := (Actual.Ancestor.Shift.Scale.constant hw
    (show 0 ≤ ((k:ℝ)+1)*L*C by positivity)).mul (short hw B).bounded
  refine ⟨G,hG,?_⟩
  filter_upwards [h₀,h₁] with s hs ht a ha x hx n hn
  rw [Screen.norm_sum]
  refine le_trans (b := ∑ _i ∈ range (k+1), L*(C*exp (reach w B s))) ?_ ?_
  · refine sum_le_sum fun d hd => ?_
    have he := mem_range_succ_iff.mp hd
    rw [Read.coordinate o u R p s n x a (he.trans hn) (belongs hf hp m i),initial hf,zero_add,
      abs_mul]
    simp only [← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((Table.norm_eval_le _ _).trans
      ((Lag.Panel.unit_input _ hx).trans (hs a ha d he))) hL
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_assoc,← mul_assoc]
  exact ht.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
