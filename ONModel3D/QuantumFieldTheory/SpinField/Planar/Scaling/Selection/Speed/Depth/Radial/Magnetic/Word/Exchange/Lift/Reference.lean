module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Square
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two reference probes are exact at their own levels. Only transporting the parent probe through its physical block incurs an error. -/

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

open Expense (pointKernel point_report)
open Survey (axis)
open Profile (base)
variable {a : Signal.Mark} {Y : Signal.Mark → ℕ × Finset Site}
    {g : Fin 2 → A → ℝ}

def read (g : Fin 2 → A → ℝ) (x : Direction) (i : Fin 2) (z : A) :=
  C (g i z) * x

omit [Nonempty A] [Fintype A] in
theorem price {z : Direction} {B D : ℝ} (hg : ∀ i y, |g i y| ≤ B)
    (hz : testNorm k r z ≤ D) (hB : 0 ≤ B) (i : Fin 2) (y : A) :
    testNorm k r (read g z i y) ≤ B*D := by
  rw [read,test_scale]
  exact mul_le_mul (hg i y) hz (apply_nonneg ..) hB

omit [Nonempty A] in
theorem reference (hb : Baseline U s n) (hc : Consistent U s n) (x : X)
    (h₀ : (0 : Site) ∈ S) (h₁ : axis a.2.1 ∈ S)
    (hp : 0 < base (Profile.test U s n (Leaf.pair K₀ Y g a))) :
    let q := table hb S x
    let f := read g (Leaf.normalizer K₀ Y g U s n x a) 0
    paired q (pointKernel A ⟨0,h₀⟩) (pointKernel A ⟨axis a.2.1,h₁⟩) f f = 1 := by
  intro q f
  have he : Profile.test U s n (value (pointKernel A ⟨0,h₀⟩) (g 0) *
      value (pointKernel A ⟨axis a.2.1,h₁⟩) (g 0)) =
      Profile.test U s n (Leaf.pair K₀ Y g a) := by
    refine Leaf.same_test hc _ _ ?_
    intro y
    rw [Pi.mul_apply,point_value,point_value]
    rfl
  unfold q f read
  rw [paired_raw,table_raw,he]
  exact Leaf.normalizer_square K₀ Y g U s n x a hp

theorem parent_reference (hp : Baseline U s n) (hq : Baseline U s (n+1))
    (hc : Consistent U s n) (hc' : Consistent U s (n+1))
    (ha : Survey.Advances K₀ (U n) (U (n+1)) s x k N η)
    (hs : S ⊆ box N) (hr : 0 ≤ r) (hu : r ≤ 1)
    (h₀ : (0 : Site) ∈ S) (h₁ : axis a.2.1 ∈ S) (hd : (0:Site) ≠ axis a.2.1)
    (e : support K₀ (single 0) ⊆ T) (e' : support K₀ (single (axis a.2.1)) ⊆ T)
    (hv : 0 < base (Profile.test U s (n+1) (Leaf.pair K₀ Y g a)))
    (hb : ∀ z, testNorm k r (read g (Leaf.normalizer K₀ Y g U s (n+1) x a) 0 z) ≤ M) :
    let q := table hp T x
    let f := read g (Leaf.normalizer K₀ Y g U s (n+1) x a) 0
    testNorm k r (paired q (sample K₀ (single 0) e) (sample K₀ (single (axis a.2.1)) e')
      (at_site 0 f) (at_site (axis a.2.1) f) - 1) ≤ ((k:ℝ)+1)*η*(M*M) := by
  intro q f
  have hM := (apply_nonneg ..).trans (hb (Classical.choice inferInstance))
  have hh := passage hp hq hc ha hs hr hu (mul_nonneg hM hM)
    (fun w => pair K₀ h₀ h₁ hd e e' w f f) (fun z => by
      rw [Pi.mul_apply,point_report,point_report]
      exact (map_mul_le_mul ..).trans (mul_le_mul (hb _) (hb _) (apply_nonneg ..) hM))
  rw [← reference hq hc' x h₀ h₁ hv]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift
end
