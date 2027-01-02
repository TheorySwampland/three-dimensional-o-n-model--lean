module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pass.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Assembly.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Account.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Account.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Account.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Account.Read

/-! Choose the common input moment before the duration and pay every intermediate step on the same short segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pass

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
open Scope (scale reach Span peak)
open Density.Terminal (defect)
open Assembly (need)
open Chain.Scale.Report.Gain.Carrier.Balance (display)

variable {j : ℕ → ℕ} {ε σ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hd : ε ≤ (Decay.actual hν).choose)
    (hw : Interior.Windows l ν hc q κ ε (Decay.actual hν).choose_spec.2.choose R)
    (ho : (0:Site) ∉ K.cell) (hm : 0 < m)
    (he : Ancestor.Spatial.Supported ν σ) (hη : η ≤ σ)
    (h₀ : Potential.Screen ν η)
    (ht' : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) (display hν).choose)
    (hW : Window l (scale j) R S)

local notation "a₀" => scale j

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 6144 in
include b h hr ht hν hd hw ho hm he hη h₀ ht' hW in
theorem journey (k e : ℕ) :
    ∃ J P B : ℕ, 2 ≤ J ∧ 2 ≤ B ∧ ∀ d : ℕ, ∃ Δ,
      Rapid l a₀ Δ ∧ ∀ᶠ s in l,
      let v := radius a₀ e s
      let n := radius a₀ (e+2) s
      let z := radius a₀ (e+4) s
      let t := d*j s
      let u := peak j e m d B s
      ∀ hs : Span m B P t v n z u (j s^2) (R s) (S s),
      ∀ x, ‖x‖ ≤ 1 → ∀ {G : ℕ → Word A n → Direction} {f : Word A v → Direction},
        G 0 = crop hs.origin f →
        BoundedJet (table (q s (R s)) (p s (R s)) (box n)) k J 1 (G 0) →
        Ancestor.Spatial.Evolves hc hκ hq Y F s x (R s) t G →
        Scope.Adjacent m B t z u (Δ s) (reading hκ hq F T Z₀ s x (R s) (j s^2) k G) := by
  obtain ⟨r₁,P₁,h₁,hrev⟩ := Account.reverse b h hr ht k
  obtain ⟨r₂,_,hread⟩ := Account.panel b h hW k
  obtain ⟨r₃,_,hdef⟩ := Account.defect_rate b h hW k
  let r := max r₁ (max r₂ r₃)
  have hr₁ : r₁ ≤ r := le_max_left ..
  have hr₂ : r₂ ≤ r := (le_max_left ..).trans (le_max_right ..)
  have hr₃ : r₃ ≤ r := (le_max_right ..).trans (le_max_right ..)
  have hr' : 0 < r := by omega
  have hk := Assembly.enough k r
  have hk' : 2 ≤ need k r := by omega
  let B := Scope.ratio P₁ m
  have hB : 16 ≤ B := Scope.ratio_floor _ _
  obtain ⟨J,P,hJ,htraj⟩ := Account.trajectory b hr ht hν hd hw ho hm he hη hW.live k e _ hk'
  refine ⟨J,max P (Far.margin k),B,hJ,by omega,fun d => ?_⟩
  have hp := Scope.peak_bound hW.live e m d B
  obtain ⟨ε₁,τ,hε₁,hτ,hrv⟩ := hrev hW.live e d
  obtain ⟨C,hC,hcost⟩ := hread hp d
  obtain ⟨O,hO,hend⟩ := hdef hp d
  obtain ⟨D',I,hD',hI,hg⟩ := htraj d
  obtain ⟨A',H,hA',hH,hwall⟩ := Account.guard b hν ht' hW.live e d k r hr' B (by omega)
  obtain ⟨Y',E,hY',hE,hval⟩ := Account.values b h hW.live d k _ hk'
  obtain ⟨L,hL,hfull⟩ := Account.full b ht hW.live hp d k (2*r) (by omega)
  obtain ⟨J',hJ',hj,hcell⟩ := Account.cell b h ht h₀ hν ht' hW d k (2*r) (by omega) B (by omega)
  refine ⟨_,Assembly.loss_rapid hW.live k (Scope.cubic hW.live hp m) hY' hA' hL hD'
    hE hJ' hH hC hτ hε₁ hO hI,?_⟩
  filter_upwards [hrv,hcost,hend,hg,hwall,hval,hfull,hcell]
    with s hrv hcost hend hg hwall hval hfull hcell
  dsimp only
  intro hspan x hx G f hinit hG hevo i hi M hM hub
  have ha := hspan.live
  have htime : i < R s := hi.trans ha
  have hj₂ : ((i+1:ℕ):ℝ) ≤ d*window a₀ s := by
    simp only [Scope.exact_window]
    exact_mod_cast (show i+1 ≤ d*j s from hi)
  have hj₁ := (Nat.cast_le (α := ℝ)).mpr (Nat.le_succ i) |>.trans hj₂
  have hn := hspan.square
  have hsize := hspan.small.trans hM
  have hsmall : 2*j s^2 ≤ M := by omega
  have hnM : radius a₀ (e+2) s ≤ M := by omega
  have hs := Scope.space (m := m) (P := P₁) (M := M) (r := j s^2)
    (by omega) (by omega) (le_refl (B*M))
  have hN := hub.trans hspan.available
  have hS := hs.large.trans hN
  have hMN : M ≤ B*M := (Nat.le_add_right M M).trans hs.twice
  have hN' := hnM.trans hMN
  have hfar : Far.margin k * radius a₀ (e+2) s ≤ M := by
    refine (Nat.mul_le_mul (le_max_right P _) (Nat.le_add_left _ 1)).trans
      (hspan.distant.trans hM)
  have hg' := hg.2.2 x hx hspan.origin
    ((Nat.mul_le_mul_right _ (le_max_left ..)).trans hspan.covered)
    ha.le hspan.short hspan.size hinit hG hevo i hi
  have hc₀ := hcost.2 x hx i htime.le hj₁
  have hc₁ := hcost.2 x hx (i+1) htime hj₂
  have hv₀ := hval.2.2 x hx i htime.le hj₁
  have hv₁ := hval.2.2 x hx (i+1) htime hj₂
  obtain ⟨c,hc'⟩ := hcell x hx i hj₁
  have hxM : window a₀ s ^ 2 ≤ M := by
    simp only [Scope.exact_window]
    exact_mod_cast hn.trans hnM
  have hm₀ := hrv x hx i htime hj₁ hs.large hN hs.paid hN'
  have hm₁ := hrv x hx i htime hj₁ hN' hN ((Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (hnM.trans ((Recovery.Layer.Band.Tree.le_combine M m).trans (Nat.le_add_right ..))) 1)).trans
      hs.paid) hN'
  refine Assembly.step hκ hq Z₀ T s x (R s+i) hc (U s x (R s+i)) F hr'
    (hh s _) (hh s _) hval.1 (zero_le_one.trans hwall.1) hfull.1 hg.1 hval.2.1
    (hj s) hwall.2.1 hg.2.1 hs hub hspan.available hsmall hnM hfar hc₁.1
    (lower hr₂ (hc₀.2 hS (hs.large.trans hub))) (lower hr₂ (hc₁.2 hN hub))
    (lower hr₁ hm₀.1)
    (reduce hr₃ (hend.2 x hx (i+1) htime hj₂ hN hub))
    (hfull.2 x hx i htime hj₁ _ hub)
    (hwall.2.2 x hx i htime hj₁ M hnM) hv₀.1 hv₁.1 hv₀.2 hv₁.2 c (hc' M hxM)
    (G i) (G (i+1)) hg'.1 ?_ ?_
  · intro hn
    exact (hg'.2 hn).mono le_rfl (by omega) le_rfl
  intro _
  exact hm₁.2 hg.1 (hg'.1.mono le_rfl (by omega) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pass
end
