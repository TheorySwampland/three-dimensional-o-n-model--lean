module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Letters
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Absolute.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Identify the diagram with the two absolute lattice sites in the gauge measurement, independently of the order of the original atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open Critical Network Filter Reference PowerSeries WordJet
open Meet (PositiveScale depth window)
open Selection.Path Selection.Path.Series Meet.Resolvent
open Network.Flow (Frame Wide)
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {s k n j m : ℕ} {a : ℤ} {x : X} {l : Filter ℕ} {w : ℕ → ℝ}

open Reconcile
open Network.Flow (Fit)
open Survey (Index)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Finset

variable {D L d e : ℕ}

theorem unmarked (hf : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z)
    (m : ℕ) (i : Fin 2) : Flow.Plain (tone hf hp m i).val.val :=
  Flow.Frame.couple_plain (first F m i) F.ends.unit

theorem card (hf : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z)
    (m : ℕ) (i : Fin 2) : (atoms (tone hf hp m i)).card = 2 :=
  atom_count (unmarked hf hp m i)

theorem code (b : Book κ) (hf : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z)
    (m : ℕ) (i : Fin 2) (hF : F.period = D) (hl : (L:ℤ) = (j:ℤ)+a) :
    (Absolute.list b (tone hf hp m i) L (atoms _)).Perm
      (pair (D^L) (distance F j a (if i = 0 then 0 else m)) (distance F j a 0)) := by
  have h₂ : (univ : Finset (Fin 2)) = ⟨([0,1] : List (Fin 2)),by simp⟩ := by
    ext u
    fin_cases u <;> simp
  rw [Absolute.list,← Multiset.coe_eq_coe,← Multiset.map_coe,Multiset.coe_toList,
    ← Multiset.map_map,Absolute.labels,labels b (unmarked hf hp m i),pins]
  change Multiset.map (Absolute.point (Signal.step F L))
    ((univ : Finset (Fin 2)).val.map fun u =>
      ((Flow.Frame.couple (first F m i) F.ends.unit).2 u).pin) = _
  rw [h₂]
  change (↑([(Collision.cell (Signal.step F L) 0,
    ⌊(first F m i).val/(Signal.step F L).val⌋₊,0),
    (Collision.cell (Signal.step F L) (Pi.single 0 1),
    ⌊F.ends.unit.val/(Signal.step F L).val⌋₊,0)] : List Signal.Mark) : Multiset Signal.Mark) = _
  rw [zero,one hF,shorter hl,ordinary hl]
  rfl

theorem site_bound {v : List Signal.Mark} (h : v.Perm (pair (width m^L) d e)) :
    ∀ i : Index v, ‖(v.get i).1‖ ≤ 12*(width m:ℝ)^(2*L+1) := by
  intro i
  have hp : 1 ≤ (width m:ℝ) := Nat.one_le_cast.mpr (width_pos m)
  have ha := h.mem_iff.mp (List.get_mem v i)
  rcases List.mem_cons.mp ha with h₀ | h₀
  · rw [h₀]
    change ‖(0:Site)‖ ≤ _
    rw [norm_zero]
    positivity
  rw [List.mem_singleton.mp h₀]
  change ‖Survey.axis (width m^L)‖ ≤ _
  rw [Magnet.norm_axis,Nat.cast_pow]
  exact (pow_le_pow_right₀ hp (by omega : L ≤ 2*L+1)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
