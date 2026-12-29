module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Exchange.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Gradient

/-! Normalized differences kill the exterior projection. The Hilbert
sum for one-site differences therefore computes the full letter sum.
For later multiplication, uniqueness is tested by moving a fixed factor
to the other side of the pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference Reference.LocalTest Meet Meet.Reading Meet.Reading.Orbit
open MeasureTheory Filter Finset
open scoped Topology Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

variable {D : Type*} {F : D → regular hk} {G : regular hk}

theorem times_hasSum (f : regular hk) (h : HasSum (fun z => (F z).val) G.val)
    (u : regular hk) (k : HasSum (fun z => (times f (F z)).val) u.val) :
    times f G = u := by
  let w := times f G - u
  have ht := (innerSL ℝ (times f w).val).hasSum h
  have hu := (innerSL ℝ w.val).hasSum k
  have he : ⟪w.val,u.val⟫ = ⟪(times f w).val,G.val⟫ :=
    hu.unique (ht.congr_fun fun z => times_inner w f (F z))
  suffices hw : w.val = 0 from sub_eq_zero.mp (Subtype.ext hw)
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  change ⟪w.val,(times f G).val - u.val⟫ = 0
  rw [inner_sub_right,times_inner,he,sub_self]

section
variable (e : Estimates hk) (i : Site) (x y : ↥({i} : Finset Site) → A)

private theorem atLetter_hasSum (h : HasSum (fun z => (F z).val) G.val) :
    HasSum (fun z => (atLetter e i x (F z)).val) (atLetter e i x G).val := by
  have hu : HasSum F G := by
    apply tendsto_subtype_rng.mpr
    simp only [Submodule.coe_sum]
    exact h
  let L : regular hk →L[ℝ] regular hk := ⟨atLetter e i x,atLetter_continuous e i x⟩
  exact ((regular hk).subtypeL.comp L).hasSum hu

end

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Layer

section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
variable (e : Estimates hk) (i : Site) (x y : ↥({i} : Finset Site) → A)

theorem letter_gradient (hh : Homogeneous q) (f : regular hk) :
    HasSum (fun u => ((atLetter e i x - atLetter e i y) (shiftMap hk hh u f)).val)
      (((atLetter e i x - atLetter e i y) (gradient hh e i f)).val) := by
  let Z (u : Site) := shiftMap hk hh u f - eliminate e i (shiftMap hk hh u f)
  have hs : HasSum (fun u => (Z u).val) (gradient hh e i f).val := by
    refine (gradient_sum hh e i f).congr_fun ?_
    intro u
    rw [show Z u = shiftMap hk hh u f - eliminate e i (shiftMap hk hh u f) from rfl,
      Submodule.coe_sub,shiftMap_apply]
    rfl
  refine ((atLetter_hasSum e i x hs).sub (atLetter_hasSum e i y hs)).congr_fun ?_
  intro u
  change _ = (atLetter e i x (Z u) - atLetter e i y (Z u)).val
  have hz := eliminate_idem e i (shiftMap hk hh u f)
  unfold Z
  rw [map_sub,map_sub,atLetter_fixed e i x hz,atLetter_fixed e i y hz,
    sub_sub_sub_cancel_right]
  rfl

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
