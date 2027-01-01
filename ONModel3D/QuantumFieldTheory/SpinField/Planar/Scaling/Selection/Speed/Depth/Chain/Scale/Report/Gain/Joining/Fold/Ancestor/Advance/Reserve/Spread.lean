module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Time.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Weight.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Ready.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Truncate.Shifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Finish.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Shifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Native
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Obtain the three propagation estimates for one actual choice of panel, displacement and unit vector. -/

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

def readings (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F : Laws A X S)
    (s : ℕ) (x : X) (j k : ℕ) {M : ℕ} (hM : M ≤ S s)
    (i : ℕ) (f : Word A M → Direction) :=
  coeff k (panel_read hκ hq F s x (j+i) hM f)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6144 in
include b hν hp ht hm hs' hη hd hw ho in
theorem spread (k r : ℕ) (hr : 0 < r) :
    ∃ J P₀ : ℕ, 2 ≤ J ∧ 1 ≤ P₀ ∧ ∃ c > (0:ℝ), ∀ γ > (0:ℝ),
    ∃ C ≥ (1:ℝ), ∃ a : ℕ, ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
    ∀ {z t M n : ℕ} (hn : n ≤ M) (hM : M ≤ S s),
      z ≤ 1 → z+t ≤ R s → t ≤ M → 4 ≤ M → P₀*(1+n) ≤ M →
      Propagation hc (P s z) (fun i d => layers hκ (hq s) (Y s x) d (R s+z+i))
        k r J t n hn (price C γ a M t) (exp (-(c*t)))
        (readings hκ hq F s x (R s+z) k hM) := by
  have hg : 0 < gapOrder k r := hr.trans_le (gap_order k r)
  obtain ⟨J₁,a₁,hJ₁,c₁,hc₁,h₁⟩ := Time.shift b hν hd hw ho hm k
    (2*(2*gapOrder k r)) (by omega)
  obtain ⟨J₂,a₂,P₂,hJ₂,c₂,hc₂,h₂⟩ := Spatial.shifted b hp ht hm hs' hη k
    (demand k (gapOrder k r)) 2 (demand_two k hg) (by decide)
  obtain ⟨J₀,L₀,_,_,h₀⟩ := Truncate.shifted b hp ht hm hs' hη k
  obtain ⟨J₃,a₃,P₃,hJ₃,c₃,hc₃,C₃,hC₃,h₃⟩ := h₀ J₀ le_rfl L₀ le_rfl
  let J := max J₁ (max J₂ J₃)
  let P₀ := max 1 (max P₂ P₃)
  let c := min c₁ (min c₂ c₃)
  have hc' : 0 < c := lt_min hc₁ (lt_min hc₂ hc₃)
  refine ⟨J,P₀,hJ₁.trans (le_max_left ..),le_max_left ..,c,hc',?_⟩
  intro γ hγ
  obtain ⟨C₁,hC₁,h₁⟩ := h₁ γ hγ
  obtain ⟨C₂,hC₂,h₂⟩ := h₂ γ hγ
  let C := max C₁ (max C₂ C₃)
  let a := max a₁ (max a₂ a₃)
  have hC : 1 ≤ C := hC₁.trans (le_max_left ..)
  refine ⟨C,hC,a,?_⟩
  filter_upwards [h₁,h₂,h₃] with s hu hv hw' x hx z t M n hn hM hz hR htM h₄ hP
  intro G g₀ U hU hinit hG hevo
  have he' : Spatial.Evolves hc hκ hq Y F s x (R s+z) t G := hevo
  have htime := hu x hx hz hR htM h₄ G U hU
    (Decay.lower hG le_rfl (by omega : 0 < J₁) (le_max_left ..)) he'
  have hspace := hv x hx hn hz hR htM ((Nat.mul_le_mul_right _
      (show P₂ ≤ P₀ by unfold P₀; omega)).trans hP)
    hU.le hinit (Decay.lower hG le_rfl (by omega : 0 < J₂) (by unfold J; omega)) he'
  have hread := hw' x hx hn hM hz hR htM ((Nat.mul_le_mul_right _
      (show P₃ ≤ P₀ by unfold P₀; omega)).trans hP)
    hU hinit (Decay.lower hG le_rfl (by omega : 0 < J₃) (by unfold J; omega)) he'
  let B := price C γ a M t
  have hB : 0 ≤ B := zero_le_one.trans (price_one hC hγ a M t)
  have ha₁ : price C₁ γ a₁ M t ≤ B :=
    price_mono (zero_le_one.trans hC₁) (le_max_left ..) (le_max_left ..) M t
  have ha₂ : price C₂ γ a₂ M t ≤ B :=
    price_mono hC₂.le ((le_max_left ..).trans (le_max_right ..))
      ((le_max_left ..).trans (le_max_right ..)) M t
  have ha₃ : price C₃ γ a₃ M t ≤ B :=
    price_mono hC₃.le ((le_max_right ..).trans (le_max_right ..))
      ((le_max_right ..).trans (le_max_right ..)) M t
  refine ⟨fun i hi => (htime i hi.le).1.mono (scale hU ha₁),
    ⟨_,(htime t le_rfl).2.mono (shrink hU hc' ha₁ hB (min_le_left ..) le_rfl)⟩,?_,?_⟩
  · intro i hi
    obtain ⟨g,hg₁,hg₂⟩ := hspace i hi
    exact ⟨g,hg₁.mono (scale hU ha₂),hg₂.mono
      (shrink hU hc' ha₂ hB ((min_le_right ..).trans (min_le_left ..)) htM)⟩
  intro i hi
  exact (hread i hi).trans (truncate hC₃ hU hγ hc' ha₃ hB
    ((min_le_right ..).trans (min_le_right ..)) htM)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve
end
