module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Sieve

/-! The inverse coordinate condition rules out any nontrivial
identification meeting the intact cube. Thus the distance needed
for the upper comparison follows from the size of the cube alone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open Arrival (place)
open NonGaussian.Bridge (freeGraph)
open NonGaussian (betaChi)
open Ring.Patch (oneRoot)
open Current.Twist.Row.Jump (full)

variable {N H l i u : ℕ} {w : Site} {R : Finset ↥(box N)}
    {S : Finset (Option ↥(box N))} {p : Option ↥(box N) → Site}

theorem Frame.exterior {E : Type} [Fintype E] {G : NonGaussian.Bridge.Graph (Option ↥(box N)) E}
    (h : Frame G (oneRoot R) S p w u) (hR : R.Nontrivial) (x : ↥(box N)) (hx : x ∈ R) :
    x.val-w ∉ box u := by
  intro hm
  have he : p none ∈ box u := by
    rw [← show oneRoot R x = none from ite_eq_left hx,h.position x hm]
    exact hm
  have hu (y : ↥(box N)) (hy : y ∈ R) : p none = y.val - w := by
    rw [← show oneRoot R y = none from ite_eq_left hy]
    exact h.preimage y (by rwa [show oneRoot R y = none from ite_eq_left hy])
  obtain ⟨a,ha,b,hb,hne⟩ := hR
  exact hne (Subtype.ext (sub_left_inj.mp ((hu a ha).symm.trans (hu b hb))))

theorem Cover.full {β : ℝ} (h : Cover H) (hH : 1 ≤ H) (hl : H+3 ≤ l)
    (hb : β ∈ Set.Icc (betaChi/2) betaChi) (hi : Weak.Peak β i)
    {q : Option ↥(box N) → ℝ} (hQ : q ≤ 1) (hR : R.Nontrivial)
    (hc : Linear.Clear (q ∘ oneRoot R) w (l*2^i)) :
    let G := Ring.identify (freeGraph (in_band hb).1.le (box N)) (oneRoot R)
    Frame G (oneRoot R) S p w (l*2^i) →
    full G q (oneRoot R ∘ place N w) β (2^i) := by
  intro G hp
  have h₀ := Nat.mul_le_mul_right (2^i) hl
  rw [Nat.add_mul] at h₀
  refine h.identified hH hb hi (fun _ hu => hc.room _ (Cut.box_subset (by omega) hu))
    ?_ hQ
  intro v hv x hx
  have h₁ : (↑(l*2^i:ℕ):ℝ) < ‖x.val-w‖ := lt_of_not_ge (mt mem_box_norm.mpr (hp.exterior hR x hx))
  have h₂ := norm_le_norm_sub_add (x.val-w) v
  rw [sub_sub] at h₂
  have h₃ := (Nat.cast_le (α := ℝ)).mpr h₀
  rw [Nat.cast_add] at h₃
  linarith only [h₁,h₂,h₃,mem_box_norm.mp hv,norm_nonneg (x.val-(w+v))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
