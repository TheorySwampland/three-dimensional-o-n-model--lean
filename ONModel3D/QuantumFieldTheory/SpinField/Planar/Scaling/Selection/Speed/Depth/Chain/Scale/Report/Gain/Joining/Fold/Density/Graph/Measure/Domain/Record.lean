module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Domain.Aperture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Return from the translated measurement to the intended lattice origin. The extra room pays for the full displacement while retaining the integer gap estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Domain

open Critical Network Filter Reference Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Allowed Ready)
open Survey (Index shell thickness extentBox)
open TreeJet.Layout (Placed Fits point diameter smallBox)
open Contact (marks Words)
open Reconcile.Transport (Position)
open scoped Classical Topology

variable {κ A : Type} [Fintype A] {F : Flow.Frame κ} {b : Book κ}
    {m g j J j' : ℕ} {K : Channel (width m) A} {ρ : Spacing}
    {ε : ℝ} {t : F.Tone} {u : Words t} {v : List Signal.Mark} {y : Site}
local notation "β" => (width m : ℝ)

variable {z : Site}


theorem space (hb : 1 < β) (hh : j'+1 ≤ J)
    (hy : ‖y‖ ≤ β^J/8) (hz : ‖y+z‖ ≤ (smallBox m j':ℝ)) :
    ‖z‖ ≤ (smallBox m J:ℝ) := by
  have h₀ : 0 ≤ β := zero_le_one.trans hb.le
  have h₁ : 2*(smallBox m j':ℝ) ≤ (smallBox m J:ℝ) := by
    have hp : (2:ℝ) ≤ β := by exact_mod_cast (show 2 ≤ width m by exact_mod_cast hb)
    have he := pow_le_pow_right₀ hb.le hh
    rw [pow_succ'] at he
    unfold smallBox
    push_cast
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hp (pow_nonneg h₀ _)).trans he) (by positivity)
  have h₂ : β^J ≤ (smallBox m J:ℝ) := by
    unfold smallBox
    push_cast
    exact le_mul_of_one_le_left (pow_nonneg h₀ _) (le_add_of_nonneg_right (by positivity))
  have ht := norm_sub_le (y+z) y
  rw [add_sub_cancel_left] at ht
  linarith only [h₁,h₂,hy,hz,ht,pow_nonneg h₀ J]

theorem spaced (h : Survey.Spaced g (v.map (Reconcile.Shift.move y))) : Survey.Spaced g v := by
  intro i l hil
  have h₀ := h (index v y i) (index v y l) ((index v y).injective.ne hil)
  simpa only [get,Reconcile.Shift.move,add_sub_add_left_eq_sub] using h₀

theorem record (hc : Meet.Mixing.Interior K) (hb : 1 < β) (hg : 0 < g) :
    ∀ᶠ J : ℕ in atTop, ∀ j' : ℕ, j'+1 ≤ J → ∀ (v : List Signal.Mark) (y : Site),
      ‖y‖ ≤ β^J/8 → Expense.Record K g j' (v.map (Reconcile.Shift.move y)) →
      (∀ i : Index v, Large m J (v.get i).2.1) → Expense.Record K g J v := by
  filter_upwards [available hc hb hg] with J hJ j' hj v y hy hp hd
  have hn : v.length ≤ j' := (List.length_map _).symm.trans_le hp.parcel.count
  refine hJ v (hn.trans (by omega)) (spaced hp.parcel.gaps.2.2.1) ?_ ?_ hd
  · intro i
    have h₀ := (hp.position (index v y i)).center_le
    rw [get] at h₀
    exact space hb hj hy h₀
  intro i
  have h₀ := hp.upper (index v y i)
  rw [get] at h₀
  exact h₀.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (width_pos m) (by omega)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Domain
end
