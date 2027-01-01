module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Linear

/-! Extend the return estimate to simultaneous unit directions with no change of the background. -/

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
open Real (exp)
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
open PowerSeries WordJet.Refine WordJet.Shield
open Reverse (Test)
open Cell (value)
open Posterior (channel)
open Update.Ring (combine_mono)

variable {I : Type} [Fintype I] (c : I → ℝ)
    (W : I → Fields X q) {s i u₀ v₀ : ℕ}

theorem sum_price {g : I → Direction} (hc : ∀ j, |c j| ≤ 1)
    (h : ∀ j, testNorm k 1 (g j) ≤ E) :
    testNorm k 1 (∑ j, C (c j)*g j) ≤ Fintype.card I * E := by
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one,map_sum,coeff_C_mul] at h ⊢
  refine (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ E ?_).trans_eq ?_
  · intro j _
    refine le_trans (sum_le_sum fun d _ => ?_) (h j)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc j)
  rw [card_univ,nsmul_eq_mul]

variable (hw : ∀ s x n i, V s x n i = ∑ j, c j • W j s x n i)

include hw in
omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem before_sum (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (hc : Meet.Mixing.Interior K) (F : Laws A X S)
    (x : X) (hn : combine n m ≤ S s) (hu : u₀ ≤ n) (f : Test A n) :
    before hκ hq hc F V s x i hn hu f =
      ∑ j, C (c j) * before hκ hq hc F (W j) s x i hn hu f := by
  exact pair_sum c (Update.average (positive (hq s i) hκ) (S s)) (fun d => F s x d i)
    hn (fun y => (channel hc n y).mean f)
    (fun j => Posterior.crop (combine_mono m hu) (Cell.block hκ hq (W j) s x i m u₀)) _
    (fun y => block_sum c W hw hκ hq s x i m u₀ _)

include hw in
omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem after_sum (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (F : Laws A X S) (x : X) (hn : n ≤ S s) (hv : v₀ ≤ n) (f : Test A n) :
    after hκ hq F V s x i hn hv f =
      ∑ j, C (c j) * after hκ hq F (W j) s x i hn hv f := by
  exact pair_sum c (Update.average (positive (hq s (i+1)) hκ) (S s)) (fun d => F s x d (i+1))
    hn f (fun j => Posterior.crop hv (value hκ hq (W j) s x (i+1) v₀)) _
    (fun y => value_sum c W hw hκ hq s x (i+1) v₀ _)

include hw in
omit [Nonempty A] [NormedSpace ℝ X] in
theorem returns_sum (h : ∀ j, |c j| ≤ 1) {E' : ℝ} (hE : Fintype.card I * E ≤ E')
    (hW : ∀ j, Returns a hκ hq hc R F (W j) k B s E) :
    Returns a hκ hq hc R F V k B s E' := by
  intro n hn hS u v hu hv hu' hv' x hx f hf
  rw [before_sum c W hw,after_sum c W hw,← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact (sum_price c h (fun j => hW j n hn hS hu hv hu' hv' x hx f hf)).trans hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
