module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Length
import Mathlib.Tactic.Linarith

/-! Reserve enough of the original depth for every finite subword and one preceding mesh. The gate words obey the same length bound as the final monomials. -/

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

open Meet.Weight (start)
open Reconcile.Dynamic (dual state)
variable [Fintype κ]

theorem reserve (hε : 0 < ε) (F : Frame κ) :
    ∃ D ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start D (F.size t),
      (∀ a : Cut.Atom (Contact.form t), Allowed a →
        F.period^(-(j:ℝ)/3) ≤ scale t a) ∧
      (∀ i, ∀ u, Ready ε t i u → u.card ≤ j) ∧
      (∀ u, Ready ε t j u → Ready ε t (j-1) u) := by
  obtain ⟨D,hD,h₀⟩ := Magnetic.Word.Geometry.third F
  obtain ⟨E,_,h₁⟩ := Magnetic.Word.Geometry.length hε F
  let M := max D E
  refine ⟨M+1,le_add_of_le_of_nonneg (hD.trans (le_max_left ..)) zero_le_one,fun t j hj => ?_⟩
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hj
  have hq := (Nat.le_ceil ((M+1)*(1+F.size t))).trans ht
  have hp := F.size_nonneg t
  have hU : D*(1+F.size t) + 1 ≤ (j:ℝ) :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left D E)
      (add_nonneg zero_le_one hp)) le_rfl) (by linarith only [hq,hp])
  have hL : E * F.size t + 1 ≤ (j:ℝ) := by
    have hM := hD.trans (le_max_left D E)
    have h := mul_le_mul_of_nonneg_right (le_max_right D E) hp
    unfold M at hq
    linarith only [h,hq,hM,hp]
  have hs : Meet.Weight.start D (F.size t) ≤ j-1 := by
    have hh : 1 ≤ j := Nat.one_le_cast.mp
      ((le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hD) (add_nonneg zero_le_one hp))).trans hU)
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hh,Nat.cast_one]
    exact le_sub_iff_add_le.mpr hU
  have hn (i u) (hu : Ready ε t i u) : u.card + 1 ≤ j := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_add,Nat.cast_one]
    exact (add_le_add (h₁ t i u hu) le_rfl).trans hL
  refine ⟨h₀ t j (by omega),fun i u hu => (Nat.le_succ _).trans (hn i u hu),?_⟩
  intro u hu
  have h := hn j u hu
  exact ⟨hu.safe,by omega,fun a ha =>
    ⟨h₀ t (j-1) (by omega) a (hu.safe.allowed a ha),(hu.units a ha).2⟩,hu.positions⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
