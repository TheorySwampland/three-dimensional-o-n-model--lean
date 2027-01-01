module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Discard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Moving a normalized pair only costs the translation tolerance times the two fixed raw charges and the two chosen root factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift

open Filter Finset Real TreeJet WordJet PowerSeries Reference
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s k j m b N : ℕ} {n : ℤ} {x : X}
    {S T : Finset Site} {K : Channel b A} {r η M : ℝ}

open UniqueCFT.Report (Law)
open Survey.History (embed support_mono)
open Meet.Erase (inputs rows)
open Entry (Ring support sample Output)
open Letter.Packet.Field.Overlap (marginal)

variable [Nonempty A] {K₀ : Channel (width m) A}
    {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]

variable {I' J' : Type} [Fintype I'] [Fintype J']
    {P : Kernel (↥S → A) I} {V : Kernel (↥S → A) J}
    {P' : Kernel (↥S → A) I'} {V' : Kernel (↥S → A) J'}
    {u : I → ℝ} {v : J → ℝ} {u' : I' → ℝ} {v' : J' → ℝ}
    {D B : ℝ} {a : Site} {w z : Direction}

theorem shifted (h : Baseline U s n) (hc : Consistent U s n)
    (hv : Move U s n x S k D η) (ha : ‖a‖ ≤ D)
    (h₁ : follows a (value P u) (value P' u'))
    (h₂ : follows a (value V v) (value V' v'))
    (hB : 0 < B) (hu : ∀ i, |u i| ≤ B) (ht : ∀ i, |v i| ≤ B)
    (hw : testNorm k r w ≤ M) (hz : testNorm k r z ≤ M)
    (hη : 0 ≤ η) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let Q := table h S x
    testNorm k r (paired Q P V (fun i => C (u i)*w) (fun i => C (v i)*z) -
      paired Q P' V' (fun i => C (u' i)*w) (fun i => C (v' i)*z)) ≤ (B*B*η)*(M*M) := by
  have hh := translate_bounded h hc hv ha (h₁.prod h₂) (mul_pos hB hB) (fun y => by
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul (value_le P hu y) (value_le V ht y) (abs_nonneg _) hB.le)
  intro Q
  rw [paired_raw,paired_raw,← sub_mul]
  exact (map_mul_le_mul ..).trans
    (mul_le_mul ((TreeJet.norm_scale hr hr' _ _).trans hh)
      ((map_mul_le_mul ..).trans (mul_le_mul hw hz (apply_nonneg ..)
        ((apply_nonneg ..).trans hw))) (apply_nonneg ..) (by positivity))

theorem point_shift (h : Baseline U s n) (hc : Consistent U s n)
    (hv : Move U s n x S k D η) (ha : ‖a‖ ≤ D) (p q : Site)
    (hp : p ∈ S) (hq : q ∈ S) (hp' : a+p ∈ S) (hq' : a+q ∈ S)
    (f : A → ℝ) (hB : 0 < B) (hf : ∀ i, |f i| ≤ B)
    (hw : testNorm k r w ≤ M) (hη : 0 ≤ η) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let Q := table h S x
    let F := fun i => C (f i)*w
    testNorm k r (paired Q (Expense.pointKernel A ⟨p,hp⟩) (Expense.pointKernel A ⟨q,hq⟩) F F -
      paired Q (Expense.pointKernel A ⟨a+p,hp'⟩) (Expense.pointKernel A ⟨a+q,hq'⟩) F F) ≤
      (B*B*η)*(M*M) :=
  shifted h hc hv ha (point_follows hp hp' rfl f) (point_follows hq hq' rfl f)
    hB hf hf hw hw hη hr hr'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift
end
