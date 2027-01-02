module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Ready
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every tracked old diagram has a valid gate program in its own normalized chart. Its measured mixed support needs only the packing allowance in addition to the tracked list. -/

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

open Filter
open Meet (PositiveScale depth window lower_depth)
open Magnetic.Word.Geometry (Margin)
variable {A A' : ℝ} {g : Sphere} {K : ℕ} {l : Filter ℕ} {w₀ : ℕ → ℝ}

def Trackable (F : Frame κ) (_b : Book κ) (ε : ℝ) (j : ℕ) (A : ℝ) : Prop :=
  ∀ t : F.Tone, F.size t ≤ A →
    (∀ a : Cut.Atom (Contact.form t), Allowed a → F.period^(-(j:ℝ)/3) ≤ scale t a) ∧
    (∀ i u, Ready ε t i u → u.card ≤ j)

theorem Trackable.mono (h : Trackable F b ε j A) (hA : A' ≤ A) :
    Trackable F b ε j A' := fun _ ht => h _ (ht.trans hA)

variable [Fintype κ]

theorem trackable (hw : PositiveScale l w₀) (hε : 0 < ε)
    (F : Frame κ) (b : Book κ) (B : ℝ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, Trackable F b ε (depth w₀ D s) (B*window w₀ s) := by
  obtain ⟨C,hC,h⟩ := reserve hε F
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C*(1+B))] with D hD
  filter_upwards [hw.large] with s hs t ht
  have hstart : Meet.Weight.start C (F.size t) ≤ depth w₀ D s := by
    apply Nat.ceil_le.mpr
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hD (zero_le_one.trans hs)).trans
      (lower_depth w₀ D s))
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hs ht) (zero_le_one.trans hC)
  exact ⟨(h t _ hstart).1,(h t _ hstart).2.1⟩


theorem Reserved.previous (h : Reserved F b t₀.val.val v g P)
    (hf : 4 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hm : Margin ε b.inner b.outer) (hε : 0 < ε) (hK : Capacity ε K)
    (hk : Trackable F b ε j A) (hsize : F.size t₀ ≤ A)
    (hd : R ≤ g.2.val)
    (hs : v.1 ≠ 0 → ∃ t, Scope t₀ t 0 0 v A) :
    Limb.Match.Previous t₀ b (Old b t₀ ε j g.1 R) (P+K) 0 0 A v := by
  intro hv
  obtain ⟨t,ht⟩ := hs hv
  obtain ⟨D,_,h₀⟩ := hm.ready b.base ((by norm_num : (2:ℝ) ≤ 4).trans hf) hB b.small
  let J := Meet.Weight.start D (F.size t)
  exact ⟨t,ε,J,ht,h₀ t J le_rfl,
    fun u hu => Or.inl (h.retain hε.le hK ht.label (hk _ hsize).1 hd hu ((hk _ ht.size).2 J u hu))⟩

theorem Tracked.previous (h : Tracked F b t₀.val.val v P)
    (hf : 4 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hm : Margin ε b.inner b.outer) (hε : 0 < ε) (hK : Capacity ε K)
    (hk : Trackable F b ε j A) (hsize : F.size t₀ ≤ A)
    (hc : Room.ClearAt F v g) (hd : R ≤ g.2.val)
    (hs : v.1 ≠ 0 → ∃ t, Scope t₀ t 0 0 v A) :
    Limb.Match.Previous t₀ b (Old b t₀ ε j g.1 R) (P+K) 0 0 A v :=
  (h.clear hf hc).previous hf hB hm hε hK hk hsize hd hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
