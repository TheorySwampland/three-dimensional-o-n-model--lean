module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Perturb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Restore
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Budget

/-! Remove one exterior perturbation by opening disjoint annuli and
using the finite degree in their deletion flags. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Reading (Hilbert)
open Meet.Taylor (table logChange loss)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {p q : Letters A} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {m s n a N I k i j : ℕ} {c d D b M κ : ℝ}
    {f g H : ∀ r, Word A r → ℝ}

open Meet.Taylor (logCost ratioCost)
open Meet.Reading (positive)
open Recovery.Layer.Band.Tree (le_combine)
variable {u l t r : ℕ} {e y : ℝ}

open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open UniqueCFT.Report
open Meet.Reading.Orbit.Insertion (Degree)
variable {X Z : Type} [Fintype X] {u₀ : X → Z} {j₀ : ℕ}

variable {v : Law (Word X N)} {z : X → Z}
    {E W B : Word X N → ℝ} {F : Finset (Fin (t+1)) → Word X N → ℝ}

theorem fibre_order (t k : ℕ) : Fibre.order t k = 2^(t+1)*(2^t*k) := Nat.le_antisymm le_rfl le_rfl

theorem fibre_exponent (t : ℕ) : Fibre.exponent t = 12*(t+1)+1 := Nat.le_antisymm le_rfl le_rfl

/-- A deletion has opened an annulus between the central test and
the exterior part of the energy. -/
def Gap (P : Precision) (v : Law (Word X N)) (z : X → Z) (k n : ℕ) (E W : Word X N → ℝ) : Prop :=
  ∃ (m l : ℕ) (hl : box l ⊆ box N) (A B : Word X N → ℝ),
    l ≤ n ∧ Shield v z m hl (P.E^k) ∧ E = A+B ∧
    (∀ x, |A x| ≤ P.H^6) ∧ (∀ x, |B x| ≤ P.H^4) ∧
    ReadsOn (fun i : ↥(box N) => i.val ∈ box m) A ∧
    ReadsOn (fun i : ↥(box N) => i.val ∈ box m) W ∧ Exterior z l B

theorem Gap.drop (h : Gap P v z k n E W) (hk : 0 < k) (hu : Fibre.Budget P t)
    (hw : ∀ x, |W x| ≤ P.H^6) (hB : Outside n B) (hb : ∀ x, |B x| ≤ P.H^5) :
    Moment v k (P.err (Fibre.exponent t+1))
      (Fibre.response v (terminal z) t (E+B) W - Fibre.response v (terminal z) t E W) := by
  obtain ⟨m,l,hl,A,C,hn,hs,rfl,ha,hc,hA,hW,hC⟩ := h
  have h₀ : Exterior z l (C+B) := by
    intro x y ht he
    refine congrArg₂ (· + ·) (hC x y ht he) (hB x y ?_)
    exact fun i hi => he i fun hh => hi (box_subset ((Nat.sub_le l 4).trans hn) hh)
  have h₁ := hu.outer hk hs le_rfl ha hA
    (fun x => (hc x).trans (P.pow_mono (by decide))) hC hw hW
  have h₂ := hu.outer hk hs le_rfl ha hA (fun x => P.abs_add (hc x) (hb x)) h₀ hw hW
  rw [add_assoc]
  exact (h₂.chain h₁.reverse hk).relax (by omega)

theorem drop_exterior (hu : Fibre.Budget P t) (hk : 0 < k)
    (hf : Degree 1 F) (hgap : ∀ R : Finset (Fin (t+1)), R.Nonempty → Gap P v z k n (F R) W)
    (hw : ∀ x, |W x| ≤ P.H^6) (hB : Outside n B) (hb : ∀ x, |B x| ≤ P.H^5) :
    Moment v k (P.err (Fibre.exponent t+2))
      (Fibre.response v (terminal z) t (F ∅+B) W - Fibre.response v (terminal z) t (F ∅) W) := by
  have he := Fibre.compare (p := v) (S := univ) (n := t) (terminal z) (terminal z) W W
    (hf.add (Degree.const 1 B)) hf (by simp) hk (P.err_nonneg (Fibre.exponent t+1))
    (fun R _ hR => (hgap R hR).drop hk hu hw hB hb)
  rw [card_univ,Fintype.card_fin] at he
  refine he.mono ?_
  rw [← P.err_next (Fibre.exponent t+1)]
  exact mul_le_mul_of_nonneg_right hu.recovery (P.err_nonneg _)

theorem Boundary.replace (h : Boundary P v j n E (F ∅))
    (hu : Fibre.Budget P t) (hk : 0 < k) (hj : Fibre.order t k ≤ j)
    (hf : Degree 1 F) (hgap : ∀ R : Finset (Fin (t+1)), R.Nonempty → Gap P v z k n (F R) W)
    (he : ∀ x, |E x| ≤ P.H^6) (hF : ∀ x, |F ∅ x| ≤ P.H^4) (hw : ∀ x, |W x| ≤ P.H^6) :
    Moment v k (P.err (Fibre.exponent t+23))
      (fun x => Fibre.response v (terminal z) t E W x - Fibre.response v (terminal z) t (F ∅) W x) := by
  obtain ⟨B,hB,hb,h₁⟩ := h.perturb hk hj hu.clipping he hF hw (terminal z)
  have h₂ := drop_exterior hu hk hf hgap hw hB hb
  exact (h₁.chain h₂ hk).relax (by unfold Fibre.exponent; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
