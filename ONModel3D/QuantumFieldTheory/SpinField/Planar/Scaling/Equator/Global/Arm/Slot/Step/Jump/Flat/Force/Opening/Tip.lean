module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Tip.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Buffer.Weak
import Mathlib.Tactic.Linarith

/-! The exterior cost of the square is paid on the bounded side of
the two-tip frame. The distant observation can therefore occupy an
arbitrary window beyond the right and lower walls. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening.Tip

open Set MeasureTheory Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse.Tube (Box)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r c d : ℝ} {V : Set ℂ}

theorem charge_le_price (he : ExteriorMonotone S) (hr : 0 < r) (hv : Sweep.Window V)
    (ha : V ⊆ {z : ℂ | r < z.re ∨ z.im < -2*r}) :
    charge S (square r) (base r) V ≤ Panel.price S (square r) (region r) (outerBox r) := by
  have g := frame hr
  have hd : Disjoint (square r) (base r) := Set.disjoint_left.mpr fun _ hz hw =>
    hz.2.1.not_ge hw.1
  have ht : Disjoint V (outerBox r) := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    exact (ha hz).elim hw.2.1.not_gt hw.2.2.1.not_gt
  have hj : Disjoint (square r) (outerBox r \ region r) :=
    Set.disjoint_left.mpr fun _ hz hw => hw.2 (Or.inl hz)
  have hu : square r ∪ (outerBox r \ region r) = outerBox r \ base r := by
    have hx := g.nested.trans g.thick
    unfold region at *
    grind
  have hy : Disjoint (base r ∪ V) (square r ∪ (outerBox r \ region r)) := by
    rw [hu]
    exact Set.disjoint_union_left.mpr ⟨Set.disjoint_left.mpr fun _ hz hw => hw.2 hz,
      ht.mono_right sdiff_subset⟩
  have h := Buffer.reverse he g.active (g.outer.sdiff g.region) ((window_base r).union hv) hj hy
  have hm : region r \ square r = base r := by unfold region; grind
  rw [hu] at h
  rw [Panel.price,hm,charge_eq S g.active (window_base r) hv,union_assoc]
  unfold region at *
  linarith only [h]

theorem bound (h : Box S Λ R) (ht : TranslationInvariant S) (hc : 0 ≤ c)
    (hS : ∀ᵐ ω ∂Sweep.law, Window.Pulse.Tube.Box.Bound Λ R ω c d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → ∀ V : Set ℂ, Sweep.Window V →
      V ⊆ {z : ℂ | r < z.re ∨ z.im < -2*r} →
      charge S (square r) (base r) V ≤ C * (1+Real.log (2+r)) := by
  obtain ⟨C,hc',hb⟩ := Loop.Radial.panels h (h.site ht) hc hS 64 (by norm_num)
  exact ⟨C,hc',fun r hr _ hv ha => (charge_le_price h.exterior hr hv ha).trans
    (hb r hr _ _ _ (frame hr))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening.Tip
