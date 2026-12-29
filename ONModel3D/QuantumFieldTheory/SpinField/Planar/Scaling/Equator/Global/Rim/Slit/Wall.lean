module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Floor

/-! # Common guards for a wall cut

Every changing panel lies well above the horizontal leg, even on
the negative roof. Only the active ends and the remote-side guard
depend on the choice of the dyadic layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {s W H r q q₀ u v d : ℝ} {x y : ℂ} {R : Reach}

theorem fixed_guard (hs : 0 < s) (hd : d < s/1000000) (hl : s/8 ≤ R.left)
    (hx : x ∈ far r q) (_hy : x.im ≤ 6*s+s) : ¬ R.face (-(3*d)) x :=
  fun h => by linarith only [hs,hd,hl,h.1,hx.2.1]

theorem wall_end {b : ℝ} (hs : Floor H s b) (hd : d < s/1000000)
    (hw : R.right ≤ 3*s) (hx : R.face (-d) x)
    (hn : |x.im-b| ≤ d) (hy : y ∉ panel W H v)
    (hc : Close d x y) : x.re < d ∨ W-d < x.re := by
  have h₁ := abs_lt.mp hc.1
  have h₂ : x.re < R.right-(-d) := hx.2.1
  exact (hs.exit hd (by linarith only [h₂,hw]) hn hy hc).imp
    (fun h => by linarith only [h₁.2,h]) (fun h => by linarith only [h₁.1,h])

theorem side (R : Reach) (hs : 0 < s) (hd : 0 < d) (hd' : d < s/1000000)
    (he : d = gap q₀ s/1000) (hu : R.left+s/8 ≤ u) (hv : v+s/8 ≤ R.right)
    (hu' : v ≤ 2*s) (hw : R.right ≤ 3*s)
    (hb : -s/16 ≤ R.floor) (hb' : R.floor ≤ -s/32)
    (L P : Port s (slice W H u v) (panel W H v) (far r q))
    (hp : 6*ρ*s ≤ P.p.re - L.p.re)
    (ht : ∀ x ∈ far r q, x.im ≤ 6*s+s → ¬ R.face (-(3*d)) x)
    (hf : ∀ x ∈ panel W H v, R.face (-d) x → ¬ R.face d x →
      ∀ y ∉ panel W H v, Close d x y → ‖x-L.p‖ < gap q₀ s ∨ ‖x-P.p‖ < gap q₀ s) :
    Nonempty (SlitData q₀ s (slice W H u v) (panel W H v) (far r q)) :=
  R.build_below (6*s) hs hd (by linarith only [hs,hd']) he L P (separated _ _ hp)
    (fun x h => by
      have hh := inside_slice hs hd' hu hv hu' hb' h
      exact ⟨hh.1,hh.2,by linarith only [hs,hu',(slice_bounds h).2.2.2.1,
        (slice_bounds h).2.2.2.2.2]⟩) ht
    (fun x h hf => by
      have hr : x.re < R.right-(-d) := hf.2.1
      exact ⟨inside_panel hs hd' hw hb h hf,
        by linarith only [hr,hw,hd',hs,(panel_low h).2.2.2]⟩)
    (panel_disjoint ..) (far_disjoint ..) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit
end
