module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Room.Pay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Shape
import Mathlib.Tactic.Linarith

/-! The two endpoint rooms have perpendicular inward normals. The
choice of the tangential sign keeps both coordinate changes proper
rotations of the averaged lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening.Room

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {X H P : Set ℂ}
    {r s : ℝ} {q : ℂ → ℂ}

def west (r : ℝ) (z : ℂ) := Complex.mk (-(z.im + 3*r/2)) z.re
def north (r : ℝ) (z : ℂ) := Complex.mk (r/2-z.re) (-z.im)

theorem west_rigid (r : ℝ) : Front.Rigid (west r) := by
  let i : Circle := ⟨Complex.I,by
    change Complex.I ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,Complex.norm_I]⟩
  refine ⟨Complex.mk (-(3*r/2)) 0,i,fun z => ?_⟩
  apply Complex.ext <;> simp [west,rotation_apply,show (i:ℂ) = Complex.I from rfl]

theorem north_rigid (r : ℝ) : Front.Rigid (north r) := by
  refine ⟨Complex.mk (r/2) 0,-1,fun z => ?_⟩
  apply Complex.ext <;> simp [north,rotation_apply,sub_eq_add_neg]

def first (r s : ℝ) := record r s ∩ left r s
def second (r s : ℝ) := record r s \ first r s

theorem window_first (r s : ℝ) : Sweep.Window (first r s) :=
  ⟨(window_record ..).measurable.inter
    ((isOpen_lt (Complex.continuous_im.add continuous_const).abs continuous_const).measurableSet.inter
      (isOpen_lt Complex.continuous_re continuous_const).measurableSet),
    (window_record r s).bounded.subset inter_subset_left⟩

theorem window_second (r s : ℝ) : Sweep.Window (second r s) :=
  (window_record r s).sdiff (window_first r s)

theorem first_bar (hr : 0 < r) (hu : s ≤ r/1024) :
    ∀ z ∈ first r s, west r z ∈ bar (r/16) (2*s) := by
  rintro z ⟨hz,hx,hy⟩
  change |-(z.im + 3*r/2)| < r/16 ∧ 0 ≤ z.re ∧ z.re < 2*s
  rw [abs_neg]
  exact ⟨hx.trans_le (by linarith only [hr,hu]),hz.1.1.1,hy⟩

theorem second_bar (hr : 0 < r) (hu : s ≤ r/1024) :
    ∀ z ∈ second r s, north r z ∈ bar (r/16) (2*s) := by
  rintro z ⟨hz,hn⟩
  obtain ⟨hx,hy⟩ := hz.2.resolve_left fun h => hn ⟨hz,h⟩
  change |r/2-z.re| < r/16 ∧ 0 ≤ -z.im ∧ -z.im < 2*s
  rw [abs_sub_comm]
  exact ⟨hx.trans_le (by linarith only [hr,hu]),neg_nonneg.mpr hz.1.1.2.2.2,
    by linarith only [hy]⟩

variable {V : Set ℂ}
    (ha : V ⊆ {z : ℂ | r < z.re ∨ z.im < -2*r})

include ha

theorem west_bottom (hr : 0 < r) {H : Set ℂ} (h : H ⊆ base r) :
    ∀ z, west r z ∈ bottom (6*(r/16)/5) (4*(r/16)) → z ∉ H ∪ (square r ∪ V) := by
  rintro z ⟨⟨hx,hy⟩,hz⟩
  have hu := abs_lt.mp hx
  change z.re < 0 at hz
  simp only [west] at hu
  rintro (hw | (hw | hw))
  · exact hz.not_ge (h hw).1
  · linarith only [hu.2,hr,hw.2.2.1,hu.1]
  exact (ha hw).elim (fun hx => by linarith only [hz,hx,hr])
    (fun hx => by linarith only [hx,hu.2,hr])

theorem north_bottom (hr : 0 < r) {H : Set ℂ} (h : H ⊆ base r) :
    ∀ z, north r z ∈ bottom (6*(r/16)/5) (4*(r/16)) → z ∉ H ∪ (square r ∪ V) := by
  rintro z ⟨⟨hx,hy⟩,hz⟩
  have hu := abs_lt.mp hx
  change -z.im < 0 at hz
  simp only [north] at hu
  rintro (hw | (hw | hw))
  · linarith only [hz,(h hw).2.2.2]
  · linarith only [hz,hw.2.2.2]
  exact (ha hw).elim (fun hx => by linarith only [hx,hu.1,hr])
    (fun hx => by linarith only [hx,hz,hr])

theorem west_top (hr : 0 < r) :
    ∀ z, west r z ∈ top (6*(r/16)/5) (4*(r/16)) →
      z ∈ first r s ∪ (base r \ first r s) ∧ z ∉ square r ∪ V := by
  rintro z ⟨⟨hx,hy⟩,hz⟩
  have hu := abs_lt.mp hx
  have hv := abs_lt.mp hy
  change 0 ≤ z.re at hz
  simp only [west] at hu hv
  have ha' : z.re < r := by linarith only [hv.2,hr]
  have hb : -2*r < z.im := by linarith only [hu.2,hr]
  have hm : z ∈ base r := ⟨hz,ha',hb,by linarith only [hu.1,hr]⟩
  have hm' : z ∈ first r s ∪ (base r \ first r s) := by
    by_cases he : z ∈ first r s
    · exact Or.inl he
    exact Or.inr ⟨hm,he⟩
  exact ⟨hm', fun h => h.elim (fun h => hz.not_gt h.2.1)
    (fun h => (ha h).elim ha'.asymm hb.asymm)⟩

theorem north_top (hr : 0 < r) (hu : s ≤ r/1024) :
    ∀ z, north r z ∈ top (6*(r/16)/5) (4*(r/16)) →
      z ∈ second r s ∪ ((base r \ first r s) \ second r s) ∧ z ∉ square r ∪ V := by
  rintro z ⟨⟨hx,hy⟩,hz⟩
  have hx' := abs_lt.mp hx
  have hy' := abs_lt.mp hy
  change 0 ≤ -z.im at hz
  simp only [north] at hx' hy'
  have ha' : z.re < r := by linarith only [hx'.1,hr]
  have hb : -2*r < z.im := by linarith only [hy'.2,hr]
  have hw : 2*s < z.re := by linarith only [hx'.2,hr,hu]
  have hm : z ∈ base r := ⟨by linarith only [hx'.2,hr],ha',hb,neg_nonneg.mp hz⟩
  have hn : z ∈ base r \ first r s := ⟨hm,fun h => hw.not_ge h.2.2.le⟩
  have hn' : z ∈ second r s ∪ ((base r \ first r s) \ second r s) := by
    by_cases he : z ∈ second r s
    · exact Or.inl he
    exact Or.inr ⟨hn,he⟩
  exact ⟨hn', fun h => h.elim (fun h => hm.1.not_gt h.2.1)
    (fun h => (ha h).elim ha'.asymm hb.asymm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening.Room
end
