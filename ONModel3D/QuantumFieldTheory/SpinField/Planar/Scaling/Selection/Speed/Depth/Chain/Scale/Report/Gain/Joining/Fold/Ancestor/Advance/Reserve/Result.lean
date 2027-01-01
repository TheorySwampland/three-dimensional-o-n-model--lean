module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Start
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Recover the native centered estimate, also when the detector starts one step later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve

open Filter Finset MeasureTheory NonGaussian Reference
open WordJet WordJet.Refine WordJet.Shield PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Actual.Jet (Fields Laws Solvers layers)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Real (exp)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Update.Ring (Step)
open Recovery.Letter (Word)
open Meet.Taylor (table)
open Recovery.Layer.Band.Tree (combine le_combine)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (crop)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k M t : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε ε₁ : ℝ}

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (hν : IsFreeBoundaryState betaChi ν) (hp : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (ht' : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) (display hν).choose)
    (he : η ≤ (Exterior.ring hν).choose) (hm : 0 < m)
    (hs' : Spatial.Supported ν ε₁) (hη : η ≤ ε₁)
    (hd : ε ≤ (Decay.actual hν).choose)
    (hw : Interior.Windows l ν hc q κ ε (Decay.actual hν).choose_spec.2.choose R)
    (ho : (0:Site) ∉ K.cell)

private theorem decay_half {ρ : ℝ} (hρ : 0 < ρ)
    (ht : (t:ℝ) ≤ 3*↑(t/2)) :
    exp (-(ρ * ↑(t/2))) ≤ exp (-(ρ/3*t)) := by
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left ht hρ.le]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6144 in
include b hν hp ht ht' he hm hs' hη hd hw ho in
theorem native (z : ℕ) (hz : z ≤ 1) (k : ℕ) :
    Coordinate.Center.Native l hκ hq (fun s => R s+z) Y F k := by
  obtain ⟨r,J,P₀,hr,hJ,hP,c,hc',hp₀⟩ := supply b hν hp ht ht' he hm hs' hη hd hw ho k
  obtain ⟨γ,hγ,ρ,hρ,hcost⟩ := total k hc'
  obtain ⟨B,hB,a,L,hseg⟩ := hp₀ γ hγ
  obtain ⟨C,hC,d,hd'⟩ := hcost hB a
  have hJ' : 0 < J := by omega
  refine ⟨weightOrder k r J,P₀,d,max 32 L,weight_two k r hJ',hP,C,hC,ρ/3,by positivity,?_⟩
  filter_upwards [hseg] with s h x hx n M t hn hL htR htn hsize hM
  have hnM : n ≤ M :=
    (Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ hP).trans hsize)
  obtain ⟨h₁,h₂,h₃⟩ := half_window (by omega : 3 ≤ t) hz htR
  have h₄ : t/2 ≤ n := by omega
  have h₅ := h₄.trans hnM
  have h₆ := h x hx hnM hM hz h₂ h₅ h₁ (by omega) hsize
  intro U hU g hg
  have hU' := zero_lt_one.trans_le hU
  have hs₀ := h₆.start hr hJ' (price_one hB hγ a M (t/2)) hc'
    (by omega) h₄ h₁ hU' hg
  have he₀ := (hd' h₅ hU').trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (decay_half hρ h₃) (by positivity)) hU'.le)
  exact hs₀.trans he₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve
end
