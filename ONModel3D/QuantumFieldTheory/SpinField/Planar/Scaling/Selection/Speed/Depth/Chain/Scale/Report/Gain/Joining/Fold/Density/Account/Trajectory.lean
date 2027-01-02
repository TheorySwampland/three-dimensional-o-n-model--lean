module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Account.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Enlarge.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Time.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Volume
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the propagated test and its discrepancy between the small test panel and each full posterior panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Account

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Update.Power (Pair extract)
open Actual.Jet (point layers following Tame input Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos)
open Potential.Posterior (Uniform Envelope)
open Potential.Center (corrected)
open Arm (Sampling)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (h : Potential.Column l R β hc hκ hq hh D hN hs ξ Y F V T)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)

local notation "Z₀" => corrected hκ hq F V
local notation "p" => (fun s i => positive (hq s i) hκ)
local notation "U" => (fun s (x : X) i => point hκ (hq s) (Y s x) (F s x) i)
local notation "W" => (fun s (x : X) i => point hκ (hq s) (Z₀ s x) (T s x) i)

open WordJet (Direction)
open PowerSeries (coeff)
open Potential.Posterior (projection crop)
open Actual.Ancestor.Advance (weighted panel_read)

open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Meet (PositiveScale window)
open Scope (Window)
open Transition (Rate Small)

open Meet.Taylor (table)
open Potential.Posterior (from_jet)
open Scope (scale)
variable {j : ℕ → ℕ} {ε σ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hd : ε ≤ (Decay.actual hν).choose)
    (hw : Interior.Windows l ν hc q κ ε (Decay.actual hν).choose_spec.2.choose R)
    (ho : (0:Site) ∉ K.cell) (hm : 0 < m)
    (he : Ancestor.Spatial.Supported ν σ) (hη : η ≤ σ)
    (ha : PositiveScale l (scale j))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
include b hr ht hν hd hw ho hm he hη ha in
theorem trajectory (k b₀ r : ℕ) (hr' : 2 ≤ r) :
    ∃ J P : ℕ, 2 ≤ J ∧ ∀ d : ℕ, ∃ D E,
      Bounded l (scale j) D ∧ Rapid l (scale j) E ∧ ∀ᶠ s in l,
      let v := radius (scale j) b₀ s
      let n := radius (scale j) (b₀+2) s
      let t := d*j s
      0 < D s ∧ 0 < E s ∧ ∀ x, ‖x‖ ≤ 1 → ∀ hv : v ≤ n,
      P*(1+v) ≤ n → t ≤ R s → t ≤ n → 4 ≤ n →
      ∀ {G : ℕ → Word A n → Direction} {f : Word A v → Direction},
      G 0 = crop hv f →
      BoundedJet (table (q s (R s)) (p s (R s)) (box n)) k J 1 (G 0) →
      Ancestor.Spatial.Evolves hc hκ hq Y F s x (R s) t G →
      ∀ i < t, Potential.Posterior.Envelope (q s (R s+i)) k r (D s) (G i) ∧
        ∀ {M : ℕ} (hn : n ≤ M), Potential.Posterior.Envelope (q s (R s+i+1)) k r (E s)
          (projection hc (p s (R s+i)) (U s x (R s+i)) hn (G i) - crop hn (G (i+1))) := by
  obtain ⟨J,a,hJ,_,_,h₀⟩ := Advance.Time.shift b hν hd hw ho hm k r hr'
  obtain ⟨C,hC,h₀⟩ := h₀ 1 one_pos
  obtain ⟨J',a',P,hJ',c,hc',B,hB,h₁⟩ := Enlarge.result b hr ht hm he hη k r hr'
  have hC' := zero_lt_one.trans_le hC
  have hB' := zero_lt_one.trans_le hB
  have hn := bounded_radius ha (b₀+2)
  refine ⟨max J J',P,hJ.trans (le_max_left ..),fun d =>
    ⟨_,_,Scope.weight ha hn a d hC'.le,(Scope.weight ha hn a' (2*d) hB'.le).times
      (rapid_radius ha (show 1 ≤ b₀+2 by omega) hc'),?_⟩⟩
  filter_upwards [h₀,h₁] with s h₀ h₁
  dsimp only
  refine ⟨by positivity,by positivity,?_⟩
  intro x hx hv hP ht' ht'' h₄ G f hi hg hevo i hit
  have h₀ := (h₀ x hx (z := 0) (t := d*j s) (by decide) (by omega) ht'' h₄
    G 1 one_pos (Decay.lower hg le_rfl (by omega) (le_max_left ..)) hevo i hit.le).1
  constructor
  · have hw := from_jet (p s (R s+i)) (by omega) h₀
    simpa only [Nat.add_zero,one_mul,mul_one,Scope.exact_window,Nat.cast_mul] using! hw
  intro M hM
  have h₁ := h₁ x hx hv ht' ht'' hP one_pos hi
    (Decay.lower hg le_rfl (by omega) (le_max_right ..)) hevo i hit hM
  have he' : (2:ℝ)*(d*j s:ℕ)-c*radius (scale j) (b₀+2) s =
      ((2*d:ℕ):ℝ)*window (scale j) s + -(c*radius (scale j) (b₀+2) s) := by
    rw [Scope.exact_window]
    push_cast
    ring
  simpa only [he',Real.exp_add,mul_one,mul_assoc] using! h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Account
end
