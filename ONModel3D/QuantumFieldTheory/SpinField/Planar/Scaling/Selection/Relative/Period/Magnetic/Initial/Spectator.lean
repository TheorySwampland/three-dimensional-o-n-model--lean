module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Leading
import Mathlib.Tactic.Ring

/-! Evaluate ordinary words against an arbitrary exterior functional.
The exterior span may contain a fixed point inside the local window.
A collision with such a point has the same zero convention as the
functional on words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open Network Network.Flow Finset Critical
open Mark (Space view word inside outside Agrees)
open Letter.Period.Magnetic.Short (locations units)
open Packing (Points)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q d : ℝ} {K : Critical.Interaction.Kernel 2}
    {L V : Space ℝ →ₗ[ℝ] ℝ} {k : ℕ} {O : Family}

def Vanishes (L : Space ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∀ w, Plain w → ¬Function.Injective (locations w) → L (word ℝ w) = 0

def spectator (K : Critical.Interaction.Kernel 2) (d : ℝ) (O : Family) : Critical.Interaction.Kernel 2 :=
  fun k c x =>
    if Function.Injective (Fin.append x (locations O)) then
      units (fun r => r^d) O *
        K (k+O.1) (Fin.append c (fun i => (O.2 i).pin.2.2)) (Fin.append x (locations O))
    else 0

def extension (K : Critical.Interaction.Kernel 2) (d : ℝ) : Submodule ℝ (Critical.Interaction.Kernel 2) :=
  Submodule.span ℝ (spectator K d '' {w | Mark.Exterior w})

variable (g : Layout F u q)

theorem Layout.plain (c : Fin k → Fin 2) (x : Points k) : Plain (g.family c x) :=
  fun _ => rfl

theorem ordinary (ha : Agrees L K d) (hs : Mobius.Table.Symmetric K)
    (c : Fin k → Fin 2) (x : Points k)
    (hi : Function.Injective x) :
    L (word ℝ (g.family c x)) = (∏ i, (g.unitAt x i).val^d) * K k c x := by
  have hw : Mark.Interior (g.family c x) := ⟨g.plain c x,hi⟩
  have hm : word ℝ (g.family c x) ∈ inside ℝ := Submodule.subset_span ⟨_,hw,rfl⟩
  rw [ha _ hm,Short.Free.encode_monic,map_smul]
  change _ • Mobius.Table.value K (Mobius.Table.monic c x) = _
  rw [Mobius.Table.value_monic hs c hi]
  rfl

theorem observe (ha : Agrees L K d) (hs : Mobius.Table.Symmetric K)
    (hz : Vanishes L) (hp : Plain O) (c : Fin k → Fin 2) (x : Points k) :
    view L O (word ℝ (g.family c x)) =
      (∏ i, (g.unitAt x i).val^d) * spectator K d O k c x := by
  let w := g.family c x
  have hw : Plain (join w O) := (g.plain c x).join hp
  have he : view L O (word ℝ w) = L (word ℝ (join w O)) := by
    rw [Mark.word_join,mul_comm]
    rfl
  rw [he]
  unfold spectator
  have hx : locations (join w O) = Fin.append x (locations O) := Short.Free.join_location w O
  split_ifs with hi
  · have hm : word ℝ (join w O) ∈ inside ℝ :=
      Submodule.subset_span ⟨_,⟨hw,show Function.Injective (locations (join w O)) from hx.symm ▸ hi⟩,rfl⟩
    rw [ha _ hm,Mark.word_join,map_mul,Short.Free.encode_monic,Short.Free.encode_monic,
      smul_mul_smul_comm]
    change Mobius.Table.value K (((∏ i, (g.unitAt x i).val^d) * units (fun r => r^d) O) •
      (Mobius.Table.monic c x * Mobius.Table.monic (fun i => (O.2 i).pin.2.2) (locations O))) = _
    rw [← Mobius.Table.monic_append,map_smul,Mobius.Table.value_monic hs _ hi,smul_eq_mul,mul_assoc]
    rfl
  rw [hz _ hw (by rwa [hx]),mul_zero]

theorem extend (ha : Agrees L K d) (hs : Mobius.Table.Symmetric K)
    (hz : Vanishes L) (hv : V ∈ outside L) :
    ∃ H ∈ extension K d, ∀ k (c : Fin k → Fin 2) (x : Points k),
      V (word ℝ (g.family c x)) = (∏ i, (g.unitAt x i).val^d) * H k c x := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨O,hO,rfl⟩ := hy
    exact ⟨_,Submodule.subset_span ⟨O,hO,rfl⟩,fun _ => observe g ha hs hz hO.1⟩
  | zero => exact ⟨0,zero_mem _,fun k c x => (mul_zero _).symm⟩
  | add y z _ _ ih jh =>
    obtain ⟨Y,hY,h⟩ := ih
    obtain ⟨Z,hZ,j⟩ := jh
    exact ⟨Y+Z,add_mem hY hZ,fun k c x => by
      rw [LinearMap.add_apply,h,j,← mul_add]
      rfl⟩
  | smul a y _ ih =>
    obtain ⟨Y,hY,h⟩ := ih
    exact ⟨a • Y,Submodule.smul_mem _ _ hY,fun k c x => by
      rw [LinearMap.smul_apply,smul_eq_mul,h,mul_left_comm]
      rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
