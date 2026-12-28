module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Row

/-! Insert a translated free box into the intact region of a
residual graph. Its exterior may have arbitrary smaller radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open StatisticalMechanics XY Prediction
open Scaling.Collision.Fusion.Estimate (H)
open Arrival (place four)

variable {β : ℝ} {N R : ℕ} {q : ↥(box N) → ℝ} {w z x u v : Site}

theorem translated (β : ℝ) (R : ℕ) (z x u v : Site) :
    H (freeLaw β (region z R)) (z+x) (z+u) (z+v) = H (freeLaw β (box R)) x u v := by
  have he : region z R = StatisticalMechanics.move z (box R) := by
    ext y
    rw [mem_region]
    simpa using (mem_move (Λ := box R) z (y-z)).symm
  have ht : translate z (freeLaw β (region z R)) = freeLaw β (box R) := by
    rw [he]
    exact translate_free_volume β z (box R) aligned
  let f (σ : SpinConfiguration 2) :=
    XY.re (point (σ x) * point (σ x) / (point (σ u) * point (σ v)))
  have hf : Continuous f := by unfold f; apply XY.continuous_re.comp; fun_prop
  have h := integral_translate z (freeLaw β (region z R)) hf
  rw [ht] at h
  exact h.symm

theorem insert_free (hb : 0 ≤ β) (hq : Linear.Clear q z R)
    (P : Site → ↥(box N)) (hp : ∀ y ∈ box R, (P y).val = z+y)
    (hx : x ∈ box R) (hu : u ∈ box R) (hv : v ∈ box R) :
    H (freeLaw β (box R)) x u v ≤ four (freeGraph hb (box N)) (P u) (P v) (P x) (P x) q := by
  have hs : region z R ⊆ box N := by
    intro y hy
    simpa using hq.room _ (mem_region.mp hy)
  have hr : restrictRadii (box N) (region z R) ≤ q := by
    intro a
    rw [restrictRadii]
    split
    · next h => exact (hq.intact a (mem_region.mp h)).ge
    · exact hq.nonneg a
  have hi (y) (hy : y ∈ box R) : (P y).val ∈ region z R := by
    rw [mem_region, hp y hy, add_sub_cancel_left]
    exact hy
  have he := cut_four hb hs (hi u hu) (hi v hv) (hi x hx)
  rw [hp x hx, hp u hu, hp v hv] at he
  rw [← translated β R z]
  exact he.symm.trans_le (Sector.residual_mono (freeGraph hb (box N)) hr _ _)

theorem place_at (hq : Linear.Clear q (w+z) R) (hx : x-z ∈ box R) :
    (place N w x).val = w+x := by
  have h : w+x ∈ box N := by
    simpa only [add_assoc,add_sub_cancel] using hq.room (x-z) hx
  rw [place, dite_eq_left h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
