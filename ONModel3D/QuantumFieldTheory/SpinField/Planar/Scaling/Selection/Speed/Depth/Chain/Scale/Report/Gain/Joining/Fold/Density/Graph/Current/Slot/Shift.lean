module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shell.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Place
import Mathlib.Tactic.FieldSimp

/-! A change of price preserves each unnormalized slot. A shift moves its integer argument before the original table is evaluated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Slot

open Filter Finset MeasureTheory Network
open Network.Flow (Frame Wide Symbol Weight)
open Fold.Time
open Touch.Halo (slot slot_pull)
open Real (exp log)
open scoped Topology Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 1536
set_option maxRecDepth 5000

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type} {F : Frame κ} {o : F.Tables} {δ τ : ℝ} {a b : P → ℝ}
    {Y : F.Quantity o P} {e : P → ℤ}

variable (T : F.Tables) (u : Wide) (n : ℤ)

theorem slot_reprice (h : Timed F τ a Y) (ha : Measurable a) (hb : Measurable b)
    (hp : ∀ p, 0 < b p) {C : ℝ} (hC : 0 ≤ C) (h₁ : ∀ p, |a p| ≤ C * b p) (p : P) :
    slot (h.reprice ha hb hp hC h₁) T u n p = slot h T u n p := by
  change τ^n.natAbs * b p * (a p / b p * h.map T (u,n,p)) * Y.weight.level u p = _
  unfold slot
  have := hp p
  field_simp

theorem slot_moved (h : Timed F τ a Y) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (he : Measurable e) (p : P) :
    slot (h.shift hτ he) T u n p = slot h T u (n-e p) p := by
  change τ^n.natAbs * (a p * (τ^(e p).natAbs)⁻¹) *
    (multiplier τ (e p) n * h.map T (u,n-e p,p)) * Y.weight.level u p = _
  have := hτ.1
  unfold multiplier slot
  field_simp

theorem slot_shift (h : Margin F δ) (hy : Timed F (Time.discount F δ) b Y)
    (hb : Measurable b) (hp : ∀ p, 0 < b p) (out : Bool) (d : ℕ) (p : P) (j : ℕ) :
    slot (Shell.shift h hy hb hp out d) T u n (p,j) =
      slot hy T u (n-Shell.jump F.long out d j) p := by
  erw [Shell.shift,slot_reprice,slot_moved,slot_pull]

open Network.Flow (Sphere Hulled Rooted)

theorem slot_sphere {q : P → Sphere} {R : P → ℝ}
    (h : Flat (Time.discount F δ) Y) (hd : Margin F δ) (hq : Measurable q)
    (hR : Measurable R) (hf : ∀ p, Fits (R p) (q p)) (p : P) :
    slot (h.onSphere hd hq hR hf) T u n p =
      slot h T u (n-F.octave (q p).2.val) p := by
  erw [Flat.onSphere,slot_reprice,slot_moved]

variable {r : ℕ}

theorem slot_hull {S : F.Quantity o (Hulled × Fin r)}
    (h : Flat (Time.discount F δ) S) (hd : Margin F δ) (p : Hulled) (i : Fin r) :
    slot (h.hull hd) T u n (p,i) =
      slot h T u (n-F.octave p.2.2.val) (p,i) := by
  erw [Flat.hull,slot_sphere]

theorem slot_atRoot {S : F.Quantity o (Rooted × Fin r)}
    (h : Flat (Time.discount F δ) S) (hd : Margin F δ) (p : Rooted) (i : Fin r) :
    slot (h.atRoot hd) T u n (p,i) =
      slot h T u (n-F.octave p.2.1.2.val) (p,i) := by
  erw [Flat.atRoot,slot_sphere]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Slot
end
