module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pillow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Labels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Whole.Equiv
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Word.Overlap
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Four.Gram
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Four

/-! The two four-hole amplitudes have overlap equal to the undoubled torus partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Four

open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open _root_.Matrix
open scoped Classical Kronecker

variable (β : Length.Band)

open Planar.Recovery.Plane.Pressure.Thermal (Cell)
open Planar.Recovery.Plane.Pressure.Thermal.Joint
  (length whole wholeEquiv whole_step fullShape openMat pairing colEquiv rowEquiv Compatible
   compatible four_labels length_alternate normalized_overlap normalized_gram)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (surface innerLabels outerLabels)
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four gluing)

set_option synthInstance.maxSize 1024

variable {N : ℕ+}

theorem whole_Z (n : ℕ) (L : ℕ+) (W H : ZMod N.val → ℕ+) :
    Periodic.Z β n L ((whole W H).step 0) ((whole W H).step 1) =
      Strip.Flat.Z β n L (length W) (length H) := by
  let X := Cell (fullShape W H)
  let Y := Strip.Flat.Section (length W) (length H)
  let g := whole W H
  let e : X ≃ Y := wholeEquiv W H
  let E : (ZMod L.val → X → Angular.Bits n) ≃ (ZMod L.val → Y → Angular.Bits n) :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.arrowCongr e (Equiv.refl _))
  rw [← Strip.Flat.trace_re β n L (length W) (length H)]
  change Periodic.Z β n L (g.step 0) (g.step 1) =
    Periodic.Z (X := Y) β n L (·+(1,0)) (·+(0,1))
  rw [Periodic.Z_eq_average, Periodic.Z_eq_average, Fintype.card_congr E]
  apply congrArg (fun z : ℝ => (Fintype.card (ZMod L.val → Y → Angular.Bits n) : ℝ)⁻¹ * z)
  refine Fintype.sum_equiv E _ _ fun u => ?_
  unfold Periodic.bondWeight
  refine Finset.prod_congr rfl fun t _ => ?_
  refine Fintype.prod_equiv e _ _ fun x => ?_
  have hE (s : ZMod L.val) (y : Y) : E u s y = u s (e.symm y) := rfl
  have h₀ : e (g.step 0 x) = e x + (1,0) := whole_step W H 0 x
  have h₁ : e (g.step 1 x) = e x + (0,1) := whole_step W H 1 x
  simp only [hE, ← h₀, ← h₁, e.symm_apply_apply]

def inner (d a b c : ℕ+) (L g n : ℕ) :=
  let l := innerLabels d a b c L n
  let D := surface (alternate d a) (alternate b c) four
  (openMat (Strip.Board.Double.layer β D n) L g).submatrix (l.prodCongr l) (Equiv.refl _)

def outer (d a b c : ℕ+) (L g n : ℕ) :=
  let r := outerLabels d a b c L n
  let D := surface (alternate d a) (alternate b c) fourᶜ
  let γ := pairing (alternate d a) (alternate b c) (A := four) (B := fourᶜ)
    (fun _ => Finset.mem_compl)
  let u := (γ 1).arrowCongr (Equiv.refl (Angular.Bits n))
  let v := (γ 0).arrowCongr (Equiv.refl (Angular.Bits n))
  (openMat (Strip.Board.Double.layer β D n) L g).submatrix (r.prodCongr r) (colEquiv L g u v)

open Planar.Recovery.Plane.Pressure.Thermal.Joint.Four (gram_submatrix)

theorem inner_gram (d a b c : ℕ+) (L g n : ℕ) :
    let l := innerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) four
    inner β d a b c L g n * (inner β d a b c L g n)ᵀ =
      (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (l.prodCongr l) (l.prodCongr l) := by
  dsimp only [inner]
  rw [gram_submatrix]
  rfl

theorem outer_gram (d a b c : ℕ+) (L g n : ℕ) :
    let r := outerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) fourᶜ
    outer β d a b c L g n * (outer β d a b c L g n)ᵀ =
      (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (r.prodCongr r) (r.prodCongr r) := by
  dsimp only [outer]
  rw [gram_submatrix]
  rfl

section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
    {d : Double X} {e : Double Y} {f : Fin 2 → Z → Z} {E : d.Site ⊕ e.Site ≃ Z}
    {γ : ∀ j, d.Cut j ≃ e.Cut j}

private theorem labels [dx : DecidableEq X] [dy : DecidableEq Y] {I : Type} [Fintype I]
    (h : Compatible d e f E γ) (n L g : ℕ) (t : ℕ+) (ht : t.val = 2*L+2*g)
    (i : I ≃ (Fin L → d.Ports n 1)) (o : I ≃ (Fin L → e.Ports n 1))
    (hio : (i.prodCongr i).trans (rowEquiv L ((γ 1).arrowCongr (Equiv.refl (Angular.Bits n)))) =
      o.prodCongr o) :
    let u := (γ 1).arrowCongr (Equiv.refl (Angular.Bits n))
    let v := (γ 0).arrowCongr (Equiv.refl (Angular.Bits n))
    let A := (openMat (Strip.Board.Double.layer β d n) L g).submatrix (i.prodCongr i) (Equiv.refl _)
    let B := (openMat (Strip.Board.Double.layer β e n) L g).submatrix (o.prodCongr o) (colEquiv L g u v)
    (A*Aᵀ).trace = Periodic.Z β n t (d.step 0) (d.step 1) ∧
      (B*Bᵀ).trace = Periodic.Z β n t (e.step 0) (e.step 1) ∧
      (A*Bᵀ).trace = Periodic.Z β n t (f 0) (f 1) := by
  rw [show dx = Classical.typeDecidableEq X from Subsingleton.elim _ _,
    show dy = Classical.typeDecidableEq Y from Subsingleton.elim _ _]
  exact trace_labels β h n L g t ht i o hio

end

set_option maxHeartbeats 800000 in
theorem traces (d a b c : ℕ+) (L g n : ℕ) (t : ℕ+) (ht : t.val = 2*L+2*g) :
    let A := inner β d a b c L g n
    let B := outer β d a b c L g n
    let i := gluing (alternate d a) (alternate b c) four
    let o := gluing (alternate d a) (alternate b c) fourᶜ
    (A*Aᵀ).trace = Periodic.Z β n t (i.step 0) (i.step 1) ∧
    (B*Bᵀ).trace = Periodic.Z β n t (o.step 0) (o.step 1) ∧
    (A*Bᵀ).trace = Strip.Flat.Z β n t (2*d+2*a) (2*b+2*c) := by
  have h := compatible (alternate d a) (alternate b c) (A := four) (B := fourᶜ)
    (fun _ => Finset.mem_compl)
  obtain ⟨hi,ho,hf⟩ := labels β h n L g t ht (innerLabels d a b c L n)
    (outerLabels d a b c L n) (four_labels d a b c L n)
  refine ⟨hi,ho,hf.trans ?_⟩
  rw [whole_Z,length_alternate,length_alternate]

def inside (d a b c : ℕ+) (L g n : ℕ) (t : ℕ+) :=
  let l := innerLabels d a b c L n
  let D := surface (alternate d a) (alternate b c) four
  (Periodic.Z β n t (D.step 0) (D.step 1))⁻¹ •
    (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (l.prodCongr l) (l.prodCongr l)

def outside (d a b c : ℕ+) (L g n : ℕ) (t : ℕ+) :=
  let l := outerLabels d a b c L n
  let D := surface (alternate d a) (alternate b c) fourᶜ
  (Periodic.Z β n t (D.step 0) (D.step 1))⁻¹ •
    (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (l.prodCongr l) (l.prodCongr l)

set_option maxHeartbeats 800000 in
theorem overlap (d a b c : ℕ+) (L g n : ℕ) (t : ℕ+) (ht : t.val = 2*L+2*g) :
    let i := gluing (alternate d a) (alternate b c) four
    let o := gluing (alternate d a) (alternate b c) fourᶜ
    Strip.Flat.Z β n t (2*d+2*a) (2*b+2*c) /
      Real.sqrt (Periodic.Z β n t (i.step 0) (i.step 1) *
        Periodic.Z β n t (o.step 0) (o.step 1)) ≤
      Balance.fidelity (inside β d a b c L g n t) (outside β d a b c L g n t) := by
  intro i o
  obtain ⟨hi,ho,hf⟩ := traces β d a b c L g n t ht
  have hi' := (Periodic.Z_pos β n t (i.step 0) (i.step 1)).trans_eq hi.symm
  have ho' := (Periodic.Z_pos β n t (o.step 0) (o.step 1)).trans_eq ho.symm
  have h := normalized_overlap (inner β d a b c L g n) (outer β d a b c L g n) hi' ho'
  rw [normalized_gram,normalized_gram,hi,ho,hf,abs_of_pos (Strip.Flat.Z_pos ..),
    inner_gram,outer_gram] at h
  exact h

open Filter StatisticalMechanics
open Planar.Recovery.Plane.Pressure.Thermal.Joint.Four (ratio)

theorem lower :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (d a b c t : ℕ+),
        R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val → R ≤ c → c.val ≤ C*R.val →
        R ≤ t → t.val ≤ C*R.val →
      ∀ᶠ n in atTop, ∀ L g : ℕ, t.val = 2*L+2*g →
        Real.exp (-(K*t.val)-ε*R.val) ≤
          Balance.fidelity (inside β d a b c L g n t) (outside β d a b c L g n t) := by
  obtain ⟨K,hK,h⟩ := Strip.Pillow.bound
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [h hC (half_pos hε)] with R hR β d a b c t hd hD ha hA hb hB hc hC' ht hT
  filter_upwards [hR β d a b c t hd hD ha hA hb hB hc hC' ht hT] with n h₀ L g htg
  obtain ⟨⟨hi,_⟩,⟨ho,_⟩,⟨hf,_⟩⟩ := h₀
  have he := Planar.Recovery.Plane.Pressure.Thermal.Pillow.card_total d a b c
  rw [mul_assoc 2] at he
  refine le_trans ?_ (overlap β d a b c L g n t htg)
  apply ratio (q := (t.val:ℝ)*Strip.Flat.pressure β)
    (Periodic.Z_pos ..) (Periodic.Z_pos ..) (Strip.Flat.Z_pos ..) he
  · rw [← mul_assoc, ← div_mul_eq_mul_div]
    exact hi
  · rw [← mul_assoc, ← div_mul_eq_mul_div]
    exact ho
  rw [← mul_assoc, ← div_mul_eq_mul_div]
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Four
end
