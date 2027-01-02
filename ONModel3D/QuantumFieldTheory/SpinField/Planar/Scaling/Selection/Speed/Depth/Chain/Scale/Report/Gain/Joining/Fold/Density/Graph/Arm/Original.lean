module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! The finite table specifies the registered template letters.
Beyond their largest sphere it agrees with the original exterior,
read at the integer sites of that same table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow Network.Flow.Mark Finset
open WordJet (Direction)
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Reconcile
open Magnetic.Word.Geometry (scene Allowed Ready)
open Contact (marks Words)
open Survey (Index)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {F : Frame κ} {b : Book κ} {z : Point 2}
    {d r : Spacing} {n : ℕ} {a : Leg} {t : F.Tone} {u : Words t} {ε : ℝ} {j : ℕ}

theorem known_radius (h : known F b z d r n a) :
    radius (a.1-z) ≤ 4 * (d * Relay.Layout.level F.ratio r n).val := by
  obtain ⟨x,hx⟩ := h
  have h' : shift z (Location.label F d r x) = a := by
    rw [hx]
    simpa only [neg_neg] using shift_back (-z) a
  rw [← h']
  simp only [shift,Location.label,Location.sphere,zero_add,add_sub_cancel_left]
  rw [Stress.Geometry.radius_smul (d * Relay.Layout.level F.ratio r x.index).property.le,mul_comm]
  refine mul_le_mul x.bound ?_ (d * Relay.Layout.level F.ratio r x.index).property.le (by norm_num)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ F.ratio_ge x.valid) r.property.le) d.property.le

def joint (b : Book κ) (t : F.Tone) (z : Point 2) (r : Spacing) (n j : ℕ)
    (U : ℕ → Point 2 → Fin 2 → Ω → Direction) (M : Signal.Mark → Ω → Direction) :=
  extend F b z (Signal.step F j) r n U (M ∘ lattice (Signal.step F j) (origin t))

theorem original_read (b : Book κ) (hu : Ready ε t j u)
    (U : ℕ → Point 2 → Fin 2 → Ω → Direction) (M : Signal.Mark → Ω → Direction)
    (hf : ∀ a ∈ u, 4 * (Signal.step F j * Relay.Layout.level F.ratio r n).val <
      radius ((lettersAt b t a).1-z)) :
    place (joint b t z r n j U M) (original b t u) =
      ∏ i : Index (marks b t j u), M ((marks b t j u).get i) := by
  refine original_eq b hu M _ fun a ha => ?_
  have hn : ¬ known F b z (Signal.step F j) r n (lettersAt b t a) :=
    fun h => (hf a ha).not_ge (known_radius h)
  rw [joint,extend,ite_eq_right hn]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
