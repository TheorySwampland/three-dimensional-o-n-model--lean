module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Enlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Choose the moment, size and decay parameters before the growth rate for both central panels. -/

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

local notation "P" => fun s z i => positive (hq s (R s+z+i)) hκ

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 6144 in
include b hν hp ht ht' he hm hs' hη hd hw ho in
theorem supply (k : ℕ) :
    ∃ r J P₀ : ℕ, 0 < r ∧ 2 ≤ J ∧ 1 ≤ P₀ ∧ ∃ c > (0:ℝ), ∀ γ > (0:ℝ),
    ∃ C ≥ (1:ℝ), ∃ a L : ℕ, ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
    ∀ {z t M n : ℕ} (hn : n ≤ M) (hM : M ≤ S s),
      z ≤ 1 → z+t ≤ R s → t ≤ M → 0 < t → L ≤ M → P₀*(1+n) ≤ M →
      Segment hc (P s z) (fun i d => layers hκ (hq s) (Y s x) d (R s+z+i))
        k r J t n hn (price C γ a M t) c
        (readings hκ hq F s x (R s+z) k hM) := by
  obtain ⟨r,a₅,hr,h₅⟩ := Finish.terminal b k
  have hr' : 0 < r := by omega
  obtain ⟨J,P₀,hJ,hP,c₁,hc₁,h₁⟩ := spread b hν hp ht hm hs' hη hd hw ho k r hr'
  have hJ' := weight_two k r (by omega : 0 < J)
  obtain ⟨a₂,h₂⟩ := Weight.segment b k (weightOrder k r J) (by omega)
  obtain ⟨c₃,hc₃,a₃,h₃⟩ := Ready.segment b hν hp ht ht' k _ (order_pos k 0 hr')
  obtain ⟨c₄,hc₄,a₄,h₄⟩ := Leakage.actual b hν he ht k
    (gapOrder k r) (hr'.trans_le (gap_order k r))
  let c := min c₁ (min c₃ c₄)
  have hc' : 0 < c := lt_min hc₁ (lt_min hc₃ hc₄)
  have hc₁' : c ≤ c₁ := min_le_left ..
  have hc₃' : c ≤ c₃ := (min_le_right ..).trans (min_le_left ..)
  have hc₄' : c ≤ c₄ := (min_le_right ..).trans (min_le_right ..)
  refine ⟨r,J,P₀,hr',hJ,hP,c,hc',?_⟩
  intro γ hγ
  obtain ⟨C₁,hC₁,a₁,h₁⟩ := h₁ γ hγ
  obtain ⟨C₂,hC₂,h₂⟩ := h₂ γ hγ
  obtain ⟨C₃,hC₃,L,h₃⟩ := h₃ γ hγ
  obtain ⟨C₄,hC₄,h₄⟩ := h₄ γ hγ
  obtain ⟨C₅,hC₅,h₅⟩ := h₅ γ hγ
  obtain ⟨C,hC,a,ha⟩ := budget (γ := γ) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
    (a₄ := a₄) (a₅ := a₅) hC₁ hC₂ hC₃ hC₄ hC₅
  refine ⟨C,hC,a,max 4 L,?_⟩
  filter_upwards [ht,h₁,h₂,h₃,h₄,h₅] with s hstep hu hv hready hleak hlast
    x hx z t M n hn hM hz hR htM ht' hL hP'
  obtain ⟨ha₁,ha₂,ha₃,ha₄,ha₅⟩ := ha M t
  have hB := zero_le_one.trans (price_one hC hγ a M t)
  refine ⟨fun i hi => (hstep (R s+z+i) (by omega)).push,?_,?_,?_,?_,?_⟩
  · intro i hi
    have h : Weights (P s z i) (fun d => layers hκ (hq s) (Y s x) d (R s+z+i))
        k (weightOrder k r J) m M (price C₂ γ a₂ M t) :=
      hv x hx hz hR hi
    exact h.mono ha₂
  · intro i hi
    exact leak_mono (hleak x hx hz hR hi M) hB hc' ha₄ hc₄'
  · intro i hi
    exact Marginal.Sheet.Ready.mono _ _ _
      (hready x hx hz hR hi (le_trans (le_max_right ..) hL) htM hn)
      (mul_le_mul ha₃ (loss_le hc' hc₃' le_rfl) (Real.exp_pos _).le hB) ha₃
  · intro g U hg
    have h := hlast x hx hM hz ht' hR (g := g) (D := U)
    rw [← Nat.add_assoc] at h
    exact (h hg).trans (mul_le_mul_of_nonneg_right ha₅ hg.1)
  exact (hu x hx hn hM hz hR htM (le_trans (le_max_left ..) hL) hP').enlarge
    hB (Real.exp_pos _).le ha₁ (loss_le hc' hc₁' le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve
end
