module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Buffer.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Buffer.Wing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Barrier

/-! Two tests on bounded regions suffice for all positive arm
lengths. The same choice of the two widths works for every pair
of arms longer than a given positive lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Buffer

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot

variable {S : Finset Sweep.Site → ℝ} {r v w l e a ε : ℝ}

theorem local_error (hs : Submodular S) (he : ExteriorMonotone S)
    (hr : 0 < r) (hl : 0 < l) (hv : 2*l ≤ v) (hw : 2*l ≤ w) (e : ℝ) :
    |contact S r (v*r) (w*r) - trial S r v w l e| ≤
      west S r l + east S r l + middle S r l e := by
  have hv' : 0 ≤ v := by linarith only [hv,hl]
  have hw' : 0 ≤ w := by linarith only [hw,hl]
  exact (contact_error hs hr hv' hw' l e).trans (add_le_add
    (add_le_add (first_le hs he hr hl hv hw') (last_le hs he hr hl hv' hw))
    (middle_le hs he ..))

def Tips (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∃ l : ℝ, 0 < l ∧ l ≤ δ ∧
    ∀ᶠ r in atTop, west S r l + east S r l ≤ δ

def Slit (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ l : ℝ, 0 < l → l ≤ 1/2 → ∀ ε > (0:ℝ), ∃ e : ℝ, 0 < e ∧ e < l ∧
    ∀ᶠ r in atTop, middle S r l e ≤ ε

theorem uniform (hs : Submodular S) (he : ExteriorMonotone S)
    (ht : Tips S) (hm : Slit S) (ha : 0 < a) (hε : 0 < ε) :
    ∃ l e : ℝ, 0 < e ∧ e < l ∧ l ≤ 1/2 ∧ ∀ᶠ r in atTop, ∀ v ≥ a, ∀ w ≥ a,
      |contact S r (v*r) (w*r) - trial S r v w l e| ≤ ε := by
  let δ := min (a/2) (min (1/2) (ε/2))
  obtain ⟨l,hl,hδ,hb⟩ := ht δ (by unfold δ; positivity)
  have ha' : 2*l ≤ a := by linarith only [hδ.trans (min_le_left ..)]
  have hl' : l ≤ 1/2 := hδ.trans ((min_le_right ..).trans (min_le_left ..))
  have hε' : δ ≤ ε/2 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨e,he',he'',hc⟩ := hm l hl hl' (ε/2) (half_pos hε)
  refine ⟨l,e,he',he'',hl',?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hb,hc] with r hr hw hc' v hv w hw'
  refine (local_error hs he hr hl (ha'.trans hv) (ha'.trans hw') e).trans ?_
  linarith only [hw,hc',hε']

theorem coarse (hs : Submodular S) (he : ExteriorMonotone S)
    (ht : Tips S) (hm : Slit S) : Coarse S := by
  obtain ⟨l,e,he',hl,hl',h⟩ := uniform hs he ht hm zero_lt_one zero_lt_one
  refine ⟨l,e,1,he',by linarith only [hl,hl'],hl.le,?_⟩
  filter_upwards [h] with r hr p hp w hw
  have hb := (abs_le.mp (hr (p^2) (by nlinarith only [hp]) w hw)).2
  linarith only [hb]

theorem fine (hs : Submodular S) (he : ExteriorMonotone S)
    (ht : Tips S) (hm : Slit S) : Fine S := by
  intro v w hv hw ε hε
  obtain ⟨l,e,he',hl,_,h⟩ := uniform hs he ht hm (lt_min hv hw) hε
  exact ⟨l,e,he',hl,h.mono fun _ hr => hr v (min_le_left ..) w (min_le_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Buffer
end
