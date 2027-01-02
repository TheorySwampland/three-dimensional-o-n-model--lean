module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Inner.Layout
import Mathlib.Tactic.Linarith

/-! Keep every child placement inside the same set of passive sites. A small exterior test sphere detects any point escaping their closed region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open MeasureTheory Network Network.Flow Critical Finset Filter
open QFTInfra.Foundation (Point Config)
open Scaling.Selection.Letter.Period.Magnetic.Placement (Layout)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart (wide)
open Placed (Span Avoid)
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {u q v s : ℝ} {ℓ N n : ℕ}
    {O : Set (Point 2)} {V : Finset Site} {L : Layout F u v n}
local notation "a₀" => Recovery.Letter.Bump.mesh N

def Contains (V : Finset Site) (s : ℝ) (O : Set (Point 2)) :=
  ∀ i ∈ V, ∀ y : Point 2, ‖y - embed i‖ ≤ s → y ∈ O

def perimeter (F : Frame κ) (N : ℕ) (s : ℝ) (V : Finset Site) :=
  {p : Item | ∀ i ∈ V, (Recovery.Letter.Bump.mesh N).val*s +
    F.protect*p.last F.ratio.val ≤ ‖p.center - (Recovery.Letter.Bump.mesh N).val • embed i‖}

theorem shrink_wide (N : ℕ) :
    (Recovery.Letter.Bump.mesh N).val * (wide N).val = 1 :=
  inv_mul_cancel₀ (Nat.cast_pos.mpr (width_pos N) : 0 < (width N:ℝ)).ne'

theorem covered (ho : Contains V s O) (hA : 1 ≤ F.protect)
    (hl : Avoid L (perimeter F N s V)) (i : Fin n) {x : Point 2}
    (hx : ‖x - L.center i‖ ≤ (L.scale i).val*u) :
    (wide N).val • x ∈ O := by
  by_contra hn
  have h₁ (j : ↥V) : (a₀).val*s < ‖x - (a₀).val • embed j.val‖ := by
    have hj := lt_of_not_ge fun h => hn (ho _ j.property _ h)
    have hr := mul_lt_mul_of_pos_left hj (a₀).property
    rw [← norm_smul_of_nonneg (a₀).property.le,smul_sub,smul_smul,shrink_wide,one_smul] at hr
    exact hr
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j : ↥V,
      (a₀).val*s + F.protect*t < ‖x - (a₀).val • embed j.val‖ := by
    refine eventually_all.mpr fun j => ?_
    have ht : Tendsto (fun t : ℝ => (a₀).val*s + F.protect*t) (𝓝[>] 0) (𝓝 ((a₀).val*s)) := by
      have hc : Continuous (fun t : ℝ => (a₀).val*s + F.protect*t) :=
        continuous_const.add (continuous_const.mul continuous_id)
      simpa only [mul_zero,add_zero] using (hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    exact ht.eventually (gt_mem_nhds (h₁ j))
  obtain ⟨t,h,ht⟩ := (h₂.and self_mem_nhdsWithin).exists
  let z : Item := Sum.inl (x,⟨t,ht⟩,0)
  have hz : z ∈ perimeter F N s V := fun j hj => (h ⟨j,hj⟩).le
  exact (lt_add_of_pos_right _ (mul_pos (zero_lt_one.trans_le hA) (show 0 < t from ht))).not_ge
    ((hl z hz i).trans hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
