module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Domain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single ring with arbitrary center and color uses the original spacing criterion. The domain and counting budget stay unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Critical Filter Finset Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open Survey (Index shell thickness district)
open Relay.Positive (Range)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j r : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {a : Signal.Mark} {σ W : ℝ} {c : Site}
    {i b : Index p}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "b₀" => (width m:ℝ)
local notation "g₁" => max g 16

theorem get_one (a : Signal.Mark) (i : Index [a]) : [a].get i = a :=
  List.mem_singleton.mp (List.get_mem _ i)

theorem translate (a : Signal.Mark)
    (h : Survey.Admissible m g 0 (6*Survey.extentBox m j) H₀ [(0,a.2.1,0)]) :
    Survey.Admissible m g 0 (6*Survey.extentBox m j) H₀ [a] := by
  refine ⟨h.1,h.2.1,fun i k hik => ?_,fun i => ?_⟩
  · exact (hik (Subsingleton.elim (show Fin 1 from i) (show Fin 1 from k))).elim
  rw [get_one a]
  have he := h.2.2.2 ⟨0,by simp⟩
  rw [get_one] at he
  exact he

theorem space (h : 1 < width m) (hc : Meet.Mixing.Interior K) (hg : 0 < g)
    (hd : Survey.Admissible m g 0 (6*Survey.extentBox m j) H₀ [a])
    (ht : ‖a.1‖ ≤ (Layout.smallBox m j : ℝ)) (hn : Range m j a.2.1) :
    Survey.sites K Y₀ [a] ⊆ box (Survey.extentBox m j) := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  have hu := Survey.support_width hc h hg hd.2.1 (hd.2.2.2 i).1 hi
  rw [get_one] at hu
  refine mem_box_norm.mpr (hu.trans ((add_le_add ht
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.ceiling) zero_le_two)).trans ?_))
  unfold Layout.smallBox Survey.extentBox
  push_cast
  exact le_of_eq (by ring)

theorem record (h : 1 < width m) (hc : Meet.Mixing.Interior K) (hg : 16 ≤ g) :
    ∀ᶠ j : ℕ in atTop, ∀ a : Signal.Mark, ‖a.1‖ ≤ (Layout.smallBox m j : ℝ) →
      Range m j a.2.1 → Expense.Record K g j [a] := by
  have hb : 1 < b₀ := by exact_mod_cast h
  have hv : 16 ≤ (g:ℝ)*1 := by rw [mul_one]; exact_mod_cast hg
  filter_upwards [Survey.annular hb
    (show 0 < Contact.sizeBox m by unfold Contact.sizeBox; positivity) 0 hv,
    Relay.Positive.fits h 1 (Expense.aperture_le m g),
    eventually_ge_atTop (25*width m)] with j ha hf hj a ht hn
  have hd : Survey.Admissible m g 0 (6*Survey.extentBox m j) (thickness 4 j) [a] := by
    apply translate
    obtain ⟨d,hd,_,he⟩ := hn
    have hs : (Relay.Positive.one d).Separate 1 := fun i t h => (h (Subsingleton.elim i t)).elim
    have hh := ha 1 (Relay.Positive.one d) hs (fun _ => hd)
    rw [Contact.sizeBox,mul_assoc,Relay.Positive.order_one] at hh
    rwa [he]
  have hg' : 0 < g := by omega
  refine ⟨hj,hc,h,hg',⟨by simp; omega,hd,space h hc hg' hd ht hn⟩,fun i => ?_,fun i => ?_⟩
  · rw [get_one]
    exact ⟨hf _ hn,ht,hj,le_rfl⟩
  rw [get_one]
  exact hn.ceiling

theorem place (h : Expense.Record K g j p) (L : ℕ) (hL : 1 ≤ L) :
    box (Survey.extentBox m j) ⊆ Relay.Layout.domain m (L*j) := by
  have he := h.large
  have hb := h.base
  have hu := Nat.le_mul_of_pos_left j hL
  exact Critical.Cut.box_subset (Nat.mul_le_mul (by omega : 1 + 11*width m ≤ L*j)
    (Nat.pow_le_pow_right (by omega : 0 < width m) hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
