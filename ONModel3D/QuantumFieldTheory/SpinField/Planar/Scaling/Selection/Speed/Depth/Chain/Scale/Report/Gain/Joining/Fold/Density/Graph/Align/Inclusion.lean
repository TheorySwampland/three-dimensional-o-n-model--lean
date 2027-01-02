module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Occurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Original

/-! An old leg outside the registered spheres uses precisely its
original integer position. The unmatched occurrences in a mixed list
come from the printed new templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network
open Network.Flow (Frame)
open Network.Flow.Mark (Leg Book resizeLeg)
open QFTInfra.Foundation (Point radius)
open Limb (lattice tied lettersAt origin known)
open Contact (marks Words)
open Survey (Index)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {j n P : ℕ} {i : ℤ}
    {t t₀ : F.Tone} {u : Words t} {u₀ : Words t₀} {ε : ℝ}
    {z : Point 2} {r : Spacing} {b : Book κ} {w : Multiset Leg}

def relabel (b : Book κ) (t : F.Tone) (i : ℤ) (u : Words t) :=
  u.map (resizeLeg (Flow.step F.period F.period_pos i) ∘ lettersAt b t)

local notation "d" => Signal.step F j
local notation "V" => mixed b t z (origin t₀) r n j i u
local notation "M" => tied F b z (origin t₀) d r n
local notation "a" => marks b t₀ j u₀

def Remote (F : Frame κ) (b : Book κ) (t : F.Tone) (z : Point 2)
    (r : Spacing) (n j : ℕ) (u : Words t) : Prop :=
  ∀ q ∈ u, 4 * (Signal.step F j * Relay.Layout.level F.ratio r n).val <
    radius ((lettersAt b t q).1-z)

theorem old_list (hw : Ready ε t₀ j u₀) (hr : Remote F b t₀ z r n j u₀) :
    (u₀.map (lettersAt b t₀)).map M = (a : Multiset Signal.Mark) := by
  rw [Multiset.map_map,marks,Short.code,← Multiset.map_coe,Multiset.coe_toList]
  refine Multiset.map_congr rfl fun q hq => ?_
  have hn : ¬ known F b z d r n (lettersAt b t₀ q) :=
    fun h => (hr _ hq).not_ge (Limb.known_radius h)
  rw [Function.comp_apply,tied,ite_eq_right hn,Limb.lattice_eq _ _ _ _ (hw.safe.allowed _ hq)]

theorem inclusion (hw : Ready ε t₀ j u₀) (hr : Remote F b t₀ z r n j u₀)
    (hs : relabel b t i u = u₀.map (lettersAt b t₀) + w) (hp : w.card ≤ P) :
    ∃ e : Index a ↪ Index V, (∀ k, (V).get (e k) = (a).get k) ∧
      (V).length ≤ (a).length + P ∧
      ∀ k, (∀ j, e j ≠ k) → ∃ q ∈ w, M q = (V).get k := by
  have he : (V : Multiset Signal.Mark) = ↑(a) + w.map M := by
    rw [mixed,← Multiset.map_coe,Multiset.coe_toList,← Multiset.map_map]
    change (relabel b t i u).map M = _
    rw [hs,Multiset.map_add,old_list hw hr]
  obtain ⟨e,h₁,h₂,h₃⟩ := embed he
  rw [Multiset.card_map] at h₃
  exact ⟨e,h₁,h₃.trans_le (Nat.add_le_add_left hp _),
    fun k hk => Multiset.mem_map.mp (h₂ k hk)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
