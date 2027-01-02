module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Assembly.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Assembly.Next
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Assembly.Parent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Assembly.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transition.Compare
import Mathlib.Tactic.Positivity

/-! The centered variation on complete nested boxes follows one step of the true small-panel test dynamics. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Assembly

open Finset Reference Filter
open Real (exp)
open Meet (PositiveScale window)
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Scope (volume volume_one count)
open scoped Classical

variable {l : Filter ℕ} {a : ℕ → ℝ} {k r m n N M h P u : ℕ}

open WordJet (Direction)
open Actual.Jet (point Fields Laws)
open Actual.Update.Power (Pair)
open Actual.Update.Ring (combine_mono combine_add)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (block_place)
open Backward (kernel covariance change)
open Potential.Posterior (projection projection_eq)
open Estimate (Limit)
open Scope (Space)
open Spread (bank packet)
open Meet.Reading (positive)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {κ B D E L J Q G : ℝ} {d : ℕ}
    {K : Channel (width m) A} {S : ℕ → ℕ} {q : ℕ → ℕ → Letters A}
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (V : Fields X q) (T : Laws A X S) (s : ℕ) (x : X) (i : ℕ)
    (hc : Meet.Mixing.Interior K) (y : ℕ → Pair A (S s))

local notation "p₀" => positive (hq s i) hκ
local notation "p₁" => positive (hq s (i+1)) hκ
local notation "R₀" => kernel hc p₀ y N
local notation "v₀" => Potential.Cell.value hκ hq V s x i
local notation "v₁" => Potential.Cell.value hκ hq V s x (i+1)
local notation "V₀" => bank hκ hq V s x i (combine M m) h
local notation "V₁" => bank hκ hq V s x (i+1) M h
local notation "Y₀" => point hκ (hq s) (V s x) (T s x) i

open PowerSeries (coeff)
open Density.Terminal (defect)
open Transition (Rate)
open Potential.Posterior (crop)
open Actual.Ancestor.Advance (panel_read)
open Backward (signed_read)
variable (F : Laws A X S)
    {H Z Y C τ ε O I : ℝ}

local notation "L₀" => panel_read hκ hq F s x i
local notation "L₁" => panel_read hκ hq F s x (i+1)
local notation "S₀" => signed_read T s x i
local notation "S₁" => signed_read T s x (i+1)
local notation "D₀" => defect hκ hq F T s x i
local notation "D₁" => defect hκ hq F T s x (i+1)

local notation "c₀" => Chain.Scale.Report.Gain.Carrier.Balance.crop
local notation "P₀" => projection hc p₀ y

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6144 in
theorem step (hr : 0 < r) (hh : Homogeneous (q s i)) (hh' : Homogeneous (q s (i+1)))
    (hY : 0 < Y) (hZ : 0 ≤ Z) (hB : 0 < B) (hD : 0 < D) (hE : 0 < E)
    (hJ : 0 < J) (hH : 0 < H) (hI : 0 < I)
    (hs : Space P m M h N) (hN : N ≤ u) (hu : u ≤ S s)
    (hsmall : 2*h ≤ M) (hn : n ≤ M) (hfar : Far.margin k*n ≤ M)
    (hF : ∀ j < k, F s x j (i+1) 1 = 0)
    (h₀ : Rate (q s i) k r C (L₀ (hs.large.trans (hN.trans hu))))
    (h₁ : Rate (q s (i+1)) k r C (L₁ (hN.trans hu)))
    (h₂ : Rate (q s i) k r ε (fun f =>
      L₀ (hs.large.trans (hN.trans hu)) f - L₁ (hN.trans hu) (P₀ hs.large f)))
    (h₃ : Controlled hκ hq T s x (i+1) F k r O (hN.trans hu))
    (h₄ : Limit (q s i) (q s (i+1)) k (2*r) B R₀)
    (h₅ : Screen hκ hq s i hc y k r M N H Z)
    (hv : Potential.Posterior.Envelope (q s i) k (need k r) Y (v₀ h))
    (hv' : Potential.Posterior.Envelope (q s (i+1)) k (need k r) Y (v₁ h))
    (hf : ∀ {w : ℕ} (hw : h ≤ w), Potential.Posterior.Envelope (q s i) k (need k r)
      E (v₀ w - crop hw (v₀ h)))
    (hf' : ∀ {w : ℕ} (hw : h ≤ w), Potential.Posterior.Envelope (q s (i+1)) k (need k r)
      E (v₁ w - crop hw (v₁ h)))
    (c : Direction) (ht : ∀ a ∈ box M,
      ∀ hf : StatisticalMechanics.move (width m • a) (box (combine M m)) ⊆ box (combine N m),
      ∀ hg : StatisticalMechanics.move a (box M) ⊆ box N,
      Potential.Posterior.Envelope (q s (i+1)) k (2*r) J
        (R₀ (Potential.Cell.block hκ hq V s x i m M ∘ c₀ hf) -
          (fun j => v₁ M (c₀ hg j)+c)))
    (g g' : Word A n → Direction)
    (hg : Potential.Posterior.Envelope (q s i) k (need k r) D g)
    (hnext : ∀ hn' : n ≤ N, Potential.Posterior.Envelope (q s (i+1)) k r I
      (P₀ hn' g - crop hn' g'))
    (hsign : ∀ hn' : n ≤ N,
      |coeff k (S₀ (hn'.trans (hN.trans hu)) g) -
        (coeff k (S₁ (hN.trans hu) (P₀ hn' g)) +
          coeff k (L₁ (hN.trans hu) (change hc p₀ y Y₀ hn' g)))| ≤ τ*D) :
    ∀ (h₆ : n ≤ combine M m+h) (h₇ : combine M m+h ≤ S s)
      (h₈ : n ≤ M+h) (h₉ : M+h ≤ S s),
      |coeff k (D₀ h₆ h₇ g V₀) - coeff k (D₁ h₈ h₉ g' V₁)| ≤
        loss k (volume m u) Y Z B D E J H C τ ε O I := by
  intro h₆ _ h₈ _
  have hk := enough k r
  have hM := (Nat.le_add_right M M).trans hs.twice
  have hm : h ≤ M := by omega
  have hQ := zero_lt_one.trans_le (volume_one m u)
  have hA := size_one hQ.le hY.le
  have hA' := zero_lt_one.trans_le hA
  have hproj := project hκ hq s i hc y h₄ hg (hn.trans hM)
  have hc₀ := cotangent hκ hq V s x i hc y hr hh hY.le hN hs h₄ hv
  have hc₁ := packet_size hκ hq V s x (i+1) hh' hr hY.le hv'
    ((hM.trans hN).trans (le_combine u m))
  have hcov := outside hκ hq V T s x i hc y hr hh hB hE.le hD hY.le hZ
    hN hs hsmall (hn.trans hM) hfar h₄ hv (hf hs.top) hg h₅
  obtain ⟨z,hz⟩ := parent hκ hq V s x i hc y hr hh hh' hB.le hE.le hJ.le
    hN hs hm h₄ (hf hm) (hf' hm) c ht
  have hleft := Transition.compare hκ hq F T s x i hc y Y₀ h₆ hs.large (hN.trans hu)
    hr hD hA' (mul_pos hB hA') (mul_pos hB hD)
    (spill_pos k hQ hY hZ hB hD hE hH) (carry_pos hQ hB hE hJ)
    g V₀ _ z hF h₀ h₁ h₂ hc₀.1 (hg.mono le_rfl (by omega) le_rfl)
    hc₀.2 hproj (hsign _) hcov hz
  have hright := next hκ hq T s x (i+1) F h₈ ((Nat.add_le_add_left hm M).trans hs.twice)
    (hN.trans hu) h₃ hI hA (hnext _) (hc₁.mono le_rfl (by omega) le_rfl)
  exact (abs_sub_le ..).trans (add_le_add hleft hright)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Assembly
end
