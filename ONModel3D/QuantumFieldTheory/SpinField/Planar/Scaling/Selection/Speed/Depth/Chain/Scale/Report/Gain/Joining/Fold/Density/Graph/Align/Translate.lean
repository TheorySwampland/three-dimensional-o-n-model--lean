module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Inclusion
import Mathlib.Tactic.Abel

/-! The old origin and the center of a measured limb translate by
the same vector. Registration, both lattice cells and all reference
units agree after translating back. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network
open Network.Flow (Frame)
open Network.Flow.Mark (Leg Book)
open QFTInfra.Foundation (Point)
open Limb (lattice tied lettersAt origin known)
open Contact (marks Words)
open Survey (Index)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {j n P : ℕ} {i : ℤ}
    {t t₀ : F.Tone} {u : Words t} {u₀ : Words t₀} {ε : ℝ}
    {z x : Point 2} {r : Spacing} {b : Book κ} {w : Multiset Leg}

theorem tied_shift (F : Frame κ) (b : Book κ) (z z₀ x : Point 2) (d r : Spacing) (n : ℕ)
    (a : Leg) :
    tied F b z z₀ d r n (Limb.shift x a) = tied F b (z-x) (z₀-x) d r n a := by
  have h : known F b z d r n (Limb.shift x a) = known F b (z-x) d r n a := by
    rw [known,known,show Limb.shift (-z) (Limb.shift x a) = Limb.shift (-(z-x)) a from
      Prod.ext (by change -z+(x+a.1) = -(z-x)+a.1; abel) rfl]
  rw [tied,tied,h]
  simp only [lattice,Limb.shift,sub_sub_sub_cancel_right,
    show x+a.1-z = a.1-(z-x) by abel,show x+a.1-z₀ = a.1-(z₀-x) by abel]

local notation "V" => mixed b t (z-x) (origin t₀-x) r n j i u
local notation "M" => tied F b z (origin t₀) (Signal.step F j) r n
local notation "old" => marks b t₀ j u₀

theorem shifted_inclusion (hw : Ready ε t₀ j u₀) (hr : Remote F b t₀ z r n j u₀)
    (hs : (relabel b t i u).map (Limb.shift x) = u₀.map (lettersAt b t₀) + w) (hp : w.card ≤ P) :
    ∃ e : Index old ↪ Index V, (∀ k, (V).get (e k) = (old).get k) ∧
      (V).length ≤ (old).length + P ∧
      ∀ k, (∀ j, e j ≠ k) → ∃ q ∈ w, M q = (V).get k := by
  have he : (V : Multiset Signal.Mark) = ↑(old) + w.map M := by
    rw [← old_list hw hr,← Multiset.map_add,← hs,Multiset.map_map]
    rw [mixed,← Multiset.map_coe,Multiset.coe_toList,← Multiset.map_map]
    exact congrArg (fun f => (relabel b t i u).map f)
      (funext fun a => (tied_shift F b z (origin t₀) x (Signal.step F j) r n a).symm)
  obtain ⟨e,h₁,h₂,h₃⟩ := embed he
  rw [Multiset.card_map] at h₃
  exact ⟨e,h₁,h₃.trans_le (Nat.add_le_add_left hp _),
    fun k hk => Multiset.mem_map.mp (h₂ k hk)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
