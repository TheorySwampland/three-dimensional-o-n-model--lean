module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Recursion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Match
import Mathlib.Tactic.NormNum

/-! The three-dimensional transfer coefficients decay with ratio
one quarter, also for the kernel of an arbitrary exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Filter Module
open Letter.Period Letter.Period.Magnetic.Germ
open Slot (Placement Room Local)
open Slot.Grid (vector block sample_block)
open Mark (Trace Bridge Linked panel gram observe Atom Chain)
open scoped Topology Classical Matrix

variable {ι κ τ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ]
    [CommRing R] [Algebra ℝ R]

def kernelMatrix (a : Chain κ R (Mark.Space R)) (P : Matrix τ κ R) (S : Matrix κ τ R)
    (n : ℕ) : Matrix τ τ R :=
  Matrix.of fun i j => (P *ᵥ a.step n (a.D (S *ᵥ Pi.single j 1))) i

def kernelRow (a : Chain κ R (Mark.Space R)) (φ : Mark.Space R →ₗ[R] R) (S : Matrix κ τ R)
    (n : ℕ) (j : τ) := a.edge φ n (a.D (S *ᵥ Pi.single j 1))

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    (s : F.Solvable τ N r o V) {u : Wide} {q : ℝ}
    (h : Room F q u (F.ratio.val^3)) (p : Placement F q)
    (S : (τ → ℝ) →L[ℝ] κ → ℝ) {P : (κ → ℝ) →L[ℝ] τ → ℝ}
    {x : (ι → ℝ) → Table.Map F.Tone} (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o u.width)
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ) (hp : F.Paid N F.bound)

local notation "Q₀" => Separated.Quotient Z M
local notation "t" => Trace.jet Z M

include hx hx₀ hp

theorem bridge_column {L : Mark.Space Q₀ →ₗ[Q₀] Q₀} {D : Module.End Q₀ (κ → Q₀)}
    {hd : ∀ y, gram (J := Separated.Quotient Z M) F L (D y) = y}
    (hb : Bridge (J := Separated.Quotient Z M) F L (panel (J := Separated.Quotient Z M) F L D hd) ((t).diagram o u x)) (j : τ) :
    vector Z M (fun z => dual s u (x z) (S (Pi.single j 1))) =
      D (realArray Z M S *ᵥ Pi.single j 1) := by
  have hc : AnalyticAt ℝ (fun _ : ι → ℝ => (Pi.single j 1 : τ → ℝ)) 0 := analyticAt_const
  have hr := real_apply Z M S hc
  rw [sampled_single] at hr
  have ha := sample_block Z M ((dual_analytic s u).comp_of_eq hx hx₀)
    (analyticAt_const (v := S (Pi.single j 1)))
  rw [dual_read Z M s hp hx hx₀ hb] at ha
  exact ha.trans (congrArg D hr)

include h s

set_option maxHeartbeats 1100000 in
theorem row_decay {L : Mark.Space Q₀ →ₗ[Q₀] Q₀} {D : Module.End Q₀ (κ → Q₀)}
    {hd : ∀ y, gram (J := Separated.Quotient Z M) F L (D y) = y} {O : Family} {U : Local F q → Mark.Space Q₀}
    {φ : Mark.Space Q₀ →ₗ[Q₀] Q₀}
    (g : Linked (J := Separated.Quotient Z M) L p (panel (J := Separated.Quotient Z M) F L D hd) ((t).diagram o u x) U O φ)
    (j : τ) (μ : Dual ℝ Q₀) :
    let a := weightedPanel (R := Separated.Quotient Z M) (panel (J := Separated.Quotient Z M) F L D hd) (F.ratio.val^3)
    ∃ C ≥ (0:ℝ), ∀ n, |μ (kernelRow (R := Separated.Quotient Z M) a φ (realArray Z M S) n j)| ≤ C * (1/4:ℝ)^n := by
  intro a
  let v (z : ι → ℝ) := dual s u (x z) (S (Pi.single j 1))
  have hv : AnalyticAt ℝ v 0 :=
    analytic_apply ((dual_analytic s u).comp_of_eq hx hx₀) analyticAt_const
  obtain ⟨C,hC,hb⟩ := geometric_arm Z M (o := o) h hx (((p.column u).analyticAt _).comp hv) O μ
  refine ⟨C,hC,fun n => ?_⟩
  let b : Atom ι F q := ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
  let T := fun z => (observe h o x O z).comp ((h.advance n).comp (p.column u))
  have he : Slot.Grid.form Z M T = a.edge φ n :=
    congrArg (fun R => R.edge n) (b.record (J := Separated.Quotient Z M) h p o t hp hx hx₀ O g)
  have ht : AnalyticAt ℝ T 0 := Chart.analytic_comp
    ((Slot.pairing_analytic h.fit.one h.upper u O o _).comp hx) analyticAt_const
  have hr := Slot.Grid.sample_form Z M ht hv
  rw [he] at hr
  have hj : vector Z M v = D (realArray Z M S *ᵥ Pi.single j 1) :=
    bridge_column s S hx hx₀ Z M hp g.bridge j
  rw [hj] at hr
  exact le_trans (le_of_eq (congrArg (fun r => |μ r|) hr.symm)) (hb n)

set_option maxHeartbeats 1200000 in
theorem kernel_sample {L : Mark.Space Q₀ →ₗ[Q₀] Q₀} {D : Module.End Q₀ (κ → Q₀)}
    {hd : ∀ y, gram (J := Separated.Quotient Z M) F L (D y) = y} {O : Family} {U : Local F q → Mark.Space Q₀}
    {φ : Mark.Space Q₀ →ₗ[Q₀] Q₀}
    (g : Linked (J := Separated.Quotient Z M) L p (panel (J := Separated.Quotient Z M) F L D hd) ((t).diagram o u x) U O φ)
    (hP : s.fold = Frame.array P) (hS : s.spread = Frame.array S)
    (n : ℕ) (i j : τ) :
    let a := weightedPanel (R := Separated.Quotient Z M) (panel (J := Separated.Quotient Z M) F L D hd) (F.ratio.val^3)
    kernelMatrix (R := Separated.Quotient Z M) a (realArray Z M P) (realArray Z M S) n i j =
      (1/4:ℝ)^n • sample Z M (Table.eval (n,i,j) ∘ (s.rates u ∘ x)) := by
  intro a
  have ht := hx.continuousAt.tendsto
  rw [hx₀] at ht
  have hr := (s.rates_analytic u).comp_of_eq hx hx₀
  let b : Atom ι F q := ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
  have he : block Z M (chainStep o u n ∘ x) = a.step n :=
    congrArg (fun R => R.step n) (b.record (J := Separated.Quotient Z M) h p o t hp hx hx₀ O g)
  have hu := (step_analytic o u n).comp_of_eq hx hx₀
  let v (z : ι → ℝ) := dual s u (x z) (S (Pi.single j 1))
  have hv : AnalyticAt ℝ v 0 :=
    analytic_apply ((dual_analytic s u).comp_of_eq hx hx₀) analyticAt_const
  have hj : vector Z M v = D (realArray Z M S *ᵥ Pi.single j 1) :=
    bridge_column s S hx hx₀ Z M hp g.bridge j
  have hg := real_apply Z M P (analytic_apply hu hv)
  rw [sample_block Z M hu hv,he,hj] at hg
  let f := Table.eval (n,i,j) ∘ (s.rates u ∘ x)
  have hvv : kernelMatrix (R := Separated.Quotient Z M) a (realArray Z M P) (realArray Z M S) n i j =
      (1/4:ℝ)^n • sample Z M f := by
    refine (congrFun hg.symm i).trans ?_
    have ht' := (t).const_mul ((1/4:ℝ)^n) (((Table.eval (n,i,j)).analyticAt _).comp hr)
    have hw := Algebra.smul_def ((1/4:ℝ)^n) (sample Z M f)
    refine Eq.trans ?_ hw.symm
    refine Eq.trans ?_ ht'
    apply Slot.Grid.congr
    filter_upwards [ht.eventually (step_near s u hP hS)] with z hz
    have hh := congrArg (entry i j) (hz n).symm
    rw [map_smul,smul_eq_mul,entry_matrix,Flow.Frame.level,pullback_apply,
      ← mul_assoc,← mul_pow,show (1/2:ℝ)*(1/2)=1/4 by norm_num] at hh
    exact hh
  exact hvv

set_option maxHeartbeats 1200000 in
theorem matrix_decay {L : Mark.Space Q₀ →ₗ[Q₀] Q₀} {D : Module.End Q₀ (κ → Q₀)}
    {hd : ∀ y, gram (J := Separated.Quotient Z M) F L (D y) = y} {O : Family} {U : Local F q → Mark.Space Q₀}
    {φ : Mark.Space Q₀ →ₗ[Q₀] Q₀}
    (g : Linked (J := Separated.Quotient Z M) L p (panel (J := Separated.Quotient Z M) F L D hd) ((t).diagram o u x) U O φ)
    (hP : s.fold = Frame.array P) (hS : s.spread = Frame.array S)
    (i j : τ) (μ : Dual ℝ Q₀) :
    let a := weightedPanel (R := Separated.Quotient Z M) (panel (J := Separated.Quotient Z M) F L D hd) (F.ratio.val^3)
    ∃ C ≥ (0:ℝ), ∀ n,
      |μ (kernelMatrix (R := Separated.Quotient Z M) a (realArray Z M P) (realArray Z M S) n i j)| ≤ C * (1/4:ℝ)^n := by
  intro a
  have hr := (s.rates_analytic u).comp_of_eq hx hx₀
  obtain ⟨C,hC⟩ := weakBound_sample Z M hr (fun n => Table.eval (n,i,j))
    (fun _ => Table.eval_contract _) μ
  refine ⟨C,(abs_nonneg _).trans (hC 0),fun n => ?_⟩
  have hvv := kernel_sample s h p S hx hx₀ Z M hp g hP hS n i j
  rw [hvv,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) n),
    mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC n) (pow_nonneg (by norm_num) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end
