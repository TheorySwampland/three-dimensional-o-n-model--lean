module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Split
import Mathlib.Tactic.FinCases

/-! # A movable angular window among four groups of events -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


open Slab.Tilt (Layer halfMap halfMap_ne_zero)

variable {I : Type*} [DecidableEq I] [Fintype I] {n : ℕ}
  {T m b : ℕ+} {r h R d N : ℕ} {a M q : ℝ} {τ : ℤ}

/-- Events in one of four ordered angular windows. -/
def piece (f : I → Fin 4) (j : Fin 4) : Finset I :=
  Finset.univ.filter fun i => f i = j

omit [DecidableEq I] in
@[simp] theorem mem_piece (f : I → Fin 4) (i : I) (j : Fin 4) :
    i ∈ piece f j ↔ f i = j := by simp [piece]

private theorem complement (f : I → Fin 4) (E : I → Event n) :
    angledProduct T m b (piece f 0)ᶜ E =
      angledProduct T m b (piece f 1) E * angledProduct T m b (piece f 2) E *
        angledProduct T m b (piece f 3) E := by
  have he : (piece f 0)ᶜ = piece f 1 ∪ piece f 2 ∪ piece f 3 := by
    ext i
    simp only [Finset.mem_compl,Finset.mem_union,mem_piece]
    generalize f i = j
    fin_cases j <;> decide
  have hd₁ : Disjoint (piece f 1) (piece f 2) := by
    simp only [Finset.disjoint_left,mem_piece]
    intro i hi
    rw [hi]
    decide
  have hd₂ : Disjoint (piece f 1 ∪ piece f 2) (piece f 3) := by
    simp only [Finset.disjoint_left,Finset.mem_union,mem_piece]
    rintro i (hi | hi) <;> rw [hi] <;> decide
  funext x
  simp only [he,angledProduct,Pi.mul_apply,Finset.prod_union hd₂,Finset.prod_union hd₁]

/-- Keep the three other windows fixed and move the first. The ordinary
time axis is unchanged when an angular path is padded with blank edges. -/
theorem Budget.four (hc : Budget n r T m b a M)
    (hg : Gaps N d r R R q) (hw : Window T h R r)
    (E : I → Event n) (f : I → Fin 4) (c : Fin 4 → ℤ)
    (h₀ : c 0+h+2*R ≤ c 1) (h₁ : c 1+h ≤ c 2) (h₂ : c 2+h ≤ c 3)
    (h₃ : c 3+h+2*R ≤ c 0+m.val)
    (ht : ∀ i, ∃ late : Bool,
      |(E i).time - (τ + (if late then ((T.val/2:ℕ):ℤ) else 0))| ≤ 2*(R:ℤ))
    (hx : ∀ i, ∃ v : ℤ, ∀ z ∈ (E i).probe.region,
      let u := (E i).time + (E i).pose.atSite z 0 - c (f i) + v*m.val
      8*(R:ℤ) ≤ u ∧ u ≤ (h:ℤ)-8*R)
    (hi : ∀ i, Set.InjOn ((E i).pose.reduce m b) ↑(E i).probe.region)
    (hd : ∀ i j, i ≠ j → ((E i).time : ZMod T.val) = (E j).time →
      Disjoint ((E i).probe.region.image ((E i).pose.reduce m b))
        ((E j).probe.region.image ((E j).pose.reduce m b))) :
    Samples N (Real.exp M) q
      (fun j : ℤ => average T m b Finset.univ (east E (piece f 0) (d*j))) := by
  have hp (j) : Placed (piece f j) E T m b (c j) τ h R := by
    refine ⟨fun i _ => ht i,?_,fun i _ => hi i,fun i _ k _ hik he =>
      hd i k hik (congrArg (fun t : ℤ => (t : ZMod T.val)) he)⟩
    intro i his
    rw [← (mem_piece f i j).mp his]
    exact hx i
  have hb (j) : Bounded (halfMap n T b) (T.val*(b.val*a)) (c j) h
      (angledProduct T m b (piece f j) E) := (hp j).bounded hc hw
  let l := (c 2 - c 1).toNat
  let k := (c 3 - c 2).toNat
  have hx₁ := (hb 1).expand (halfMap_ne_zero _ _ _) hc.angle_norm le_rfl
    (k := l) (by dsimp [l]; omega)
  have hx₂ := (hb 2).expand (halfMap_ne_zero _ _ _) hc.angle_norm le_rfl
    (k := k) (by dsimp [k]; omega)
  have hz := (hx₁.mul hx₂ (by dsimp [l]; omega)).mul (hb 3) (by dsimp [l,k]; omega)
  let s := m.val-(2*R+h+2*R)
  refine hc.move_angle (k := s) hg (hb 0) ?_ (by dsimp [s]; omega)
  rw [complement]
  exact hz.expand (halfMap_ne_zero _ _ _) hc.angle_norm h₀ (by dsimp [l,k,s]; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
