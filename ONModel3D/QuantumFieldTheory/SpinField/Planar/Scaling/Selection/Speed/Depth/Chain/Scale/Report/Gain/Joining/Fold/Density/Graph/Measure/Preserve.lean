module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Length

/-! Every measured state of a tracked diagram uses the original words and only the reserved number of additional labels. The same bound includes every slot of its gate matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready)
open Limb (lettersAt)
open Contact (Words)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {j P : ℕ}
    {z : Point 2} {ε R : ℝ} {u : Words t} {w : Multiset Leg}
    {O : Multiset Leg → Prop}
    {L L' : Space Direction →ₗ[Direction] Direction}

open Critical (Spacing)
open Magnetic.Word.Geometry (Allowed scene)
open Flow.Mark.Tree (data item item_draw)
open Flow.Slot (shrinkBy)
variable {v v₀ v₁ : Flow.Family} {i h : Item} {q : Leg} {d B : ℝ} {τ : Spacing}
    {a : Cut.Atom (Contact.form t)} {p : ℕ}

open Finset
variable {t₀ : F.Tone} {j' : ℕ} {c : Spacing} {s : Finset (Cut.Atom (Contact.form t))}

open Reconcile.Dynamic (state dual)
open Meet.Weight (start)

variable {g : Sphere} {K P₁ Q : ℕ} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem Tracked.contains (h : Tracked F b t₀.val.val v P)
    (hε : 0 ≤ ε) (hf : 4 ≤ F.protect) (hc : Room.ClearAt F v g) (hK : Capacity ε K)
    (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (h₀ : ∀ a : Cut.Atom (Contact.form t₀), Allowed a →
      F.period^(-(j:ℝ)/3) ≤ scale t₀ a)
    (hR : R ≤ g.2.val) (hj : ∀ u, Ready ε t j' u → u.card ≤ j) :
    Contains (Mixed (Old b t₀ ε j g.1 R) (P+K)) b t (unit F v) ε j' :=
  fun u hu => Or.inl (h.retain hε hf hc hK ht h₀ hR hu (hj u hu))

theorem Tracked.preserve (h : Tracked F b t₀.val.val v P)
    (hε : 0 ≤ ε) (hf : 4 ≤ F.protect) (hc : Room.ClearAt F v g) (hK : Capacity ε K)
    (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (h₀ : ∀ a : Cut.Atom (Contact.form t₀), Allowed a →
      F.period^(-(j:ℝ)/3) ≤ scale t₀ a)
    (hR : R ≤ g.2.val) (hj : ∀ u, Ready ε t j' u → u.card ≤ j)
    (hfit : Fit F) (hv : Contact.Valid b t ε j')
    (ha : Agrees L L' (Old b t₀ ε j g.1 R) P₁) (hp : P+K+Q ≤ P₁) :
    state b L' (dual b L') F v = state b L (dual b L) F v ∧
      Supported (Mixed (Old b t₀ ε j g.1 R) (P+K)) (state b L (dual b L) F v) ∧
      Agrees L L' (Mixed (Old b t₀ ε j g.1 R) (P+K)) Q := by
  have hh := ha.extend hp
  obtain ⟨he,hs⟩ := (h.contains hε hf hc hK ht h₀ hR hj).actual hfit ht hv hh
  exact ⟨he,hs,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
