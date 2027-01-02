module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The full reference charge can be obtained from a single mark at
the origin. Its reference distance can move with the retained depth.
This does not impose any lower bound on other cuts of the relay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Reference Finset Filter TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (width_extent)
open Survey (extentBox thickness)
open Seed (Stencil)
open QFTInfra.Foundation (radius)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m N j n : ℕ} {ρ : Spacing}
    {K : Channel (width m) A}
local notation "b" => (width m:ℝ)

def Range (m j n : ℕ) : Prop :=
  ∃ d : Spacing, (width m:ℝ)^(-(j:ℝ)/3) ≤ d.val ∧ d.val ≤ 1 ∧ n = ⌊(width m:ℝ)^j*d.val⌋₊

theorem Range.upper (h : Range m j n) : n ≤ width m^j := by
  obtain ⟨d,_,hd,rfl⟩ := h
  exact Nat.floor_le_of_le (by rw [Nat.cast_pow]; exact mul_le_of_le_one_right (by positivity) hd)

theorem Range.ceiling (h : Range m j n) : n ≤ width m * width m^j :=
  h.upper.trans (Nat.le_mul_of_pos_left _ (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _))

theorem fits (h : 1 < width m) (N : ℕ) (hρ : ρ.val ≤ 1) :
    ∀ᶠ j : ℕ in atTop, ∀ a : Signal.Mark, Range m j a.2.1 →
      TreeJet.Layout.Fits m N j (TreeJet.Layout.diameter ρ a) := by
  have hb : 1 < b := by exact_mod_cast h
  obtain ⟨g,hg⟩ := exists_nat_ge (32 / ρ.val)
  rw [div_le_iff₀ ρ.property,mul_comm] at hg
  filter_upwards [TreeJet.Layout.third_room N hb (Contact.sizeBox m) g] with j hj a ha
  have hu := ha.ceiling
  obtain ⟨d,hd,_,he⟩ := ha
  have hv := TreeJet.Layout.shrink (a := a) (m := m) (j := j) (N := N) hg (by
    rw [he]
    exact hj _ hd)
  obtain ⟨h₁,h₂⟩ := TreeJet.Layout.third_fit hb
    (show 0 < Contact.sizeBox m by unfold Contact.sizeBox; positivity) (by decide : 0 < 32) hv
  refine ⟨⟨h,h₁⟩,?_,?_⟩
  · rw [TreeJet.Layout.cell,width_extent]
    exact h₂
  exact (Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)).trans hu

def one (d : Spacing) : Stencil 1 := ⟨fun _ => 0,fun _ => d,fun _ => 0⟩

theorem order_one (d : Spacing) (m j : ℕ) :
    (one d).order m j = [(0,⌊(width m:ℝ)^j*d.val⌋₊,0)] := by
  rw [Stencil.order,List.ofFn_succ,List.ofFn_zero]
  congr 2
  funext i
  change ⌊(width m:ℝ)^j * (0:ℝ)⌋ = (0:ℤ)
  simp

theorem parcel (h : 1 < width m) (hc : Meet.Mixing.Interior K) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, Range m j n → Contact.Parcel m 16 0 j K [(0,n,0)] := by
  have hb : 1 < b := by exact_mod_cast h
  filter_upwards [eventually_ge_atTop 1,Survey.annular hb
    (show 0 < Contact.sizeBox m by unfold Contact.sizeBox; positivity) 0
    (g := 16) (ε := 1) (by norm_num)] with j hj hv n hn
  obtain ⟨d,hd,hu,rfl⟩ := hn
  have hs : (one d).Separate 1 := fun i t h => (h (Subsingleton.elim i t)).elim
  have ha := hv 1 (one d) hs (fun _ => hd)
  rw [Contact.sizeBox,mul_assoc] at ha
  refine ⟨hj,?_,?_⟩
  · rwa [order_one] at ha
  rw [← order_one]
  exact Survey.enclosed hc hb (by decide : 0 < 16) _ (fun i => by
    change radius (0 : Fin 3 → ℝ) ≤ _
    simp only [show radius (0 : Fin 3 → ℝ) = 0 by simp [radius]]
    positivity) (fun _ => hu.trans hb.le) ha

theorem record (h : 1 < width m) (hc : Meet.Mixing.Interior K) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, Range m j n → Expense.Record K 16 j [(0,n,0)] := by
  filter_upwards [parcel h hc,fits h 1 (Expense.aperture_le m 16),
    eventually_ge_atTop (25*width m)] with j hp hf hj n hn
  have he (i : Survey.Index [(0,n,0)]) : [(0,n,0)].get i = ((0,n,0) : Signal.Mark) :=
    List.mem_singleton.mp (List.get_mem _ i)
  refine ⟨hj,hc,h,by decide,hp n hn,fun i => ?_,fun i => ?_⟩
  · rw [he]
    exact ⟨hf _ hn,by rw [norm_zero]; positivity,hj,le_rfl⟩
  rw [he]
  exact hn.ceiling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
