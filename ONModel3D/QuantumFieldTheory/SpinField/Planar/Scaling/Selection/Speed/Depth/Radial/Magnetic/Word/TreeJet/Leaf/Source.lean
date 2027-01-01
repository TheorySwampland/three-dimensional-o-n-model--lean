module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Divisor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Test
import Mathlib.Tactic.Ring

/-! Read one normalized marker against a test on its thin ring. This identity holds before any Taylor truncation and uses the actual pair of the marked observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Critical Reference
open Survey (Index sites included Record Output singleDraw)
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Profile (Panel base unitSeries)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℕ} (K : Channel (width b) A) (Y : Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X)
    (a : Signal.Mark) (w : List Signal.Mark) {S : Finset Site}
local notation "V" => Survey.support K Y a
local notation "G" => Profile.test U s n
local notation "P" => Survey.panel K Y m w
local notation "R" => fun i : Index w => Y (w.get i)

open Meet.Mixing (mean)


theorem law_single {Ω I : Type} [Fintype Ω] [Fintype I] (Q : Model Ω) (T : Kernel Ω I)
    (f g : I → Direction) :
    Q.law (report T (f*g)) = ∑ i, (Q.raw fun y => T.prob y i) * f i * g i := by
  simp only [Model.raw,Model.law,report,Pi.mul_apply,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

theorem law_mark {Ω I : Type} [Fintype Ω] [Fintype I] (Q : Model Ω) (T : Kernel Ω I)
    (f : Ω → ℝ) (v : Direction) (g : I → Direction) :
    Q.law ((fun y => C (f y) * v) * report T g) =
      ∑ i, (Q.raw fun y => T.prob y i * f y) * v * g i := by
  simp only [Model.raw,Model.law,report,Pi.mul_apply,map_mul,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {U s n} (hb : Baseline U s n)
    (hp : Entry.support K (Y a) ⊆ S) (ha : a.1 ∈ S)
local notation "Q₀" => table hb S x
local notation "T₀" => Entry.sample K (Y a) hp

def marker (m : Fin 2 → A → ℝ) (a : Signal.Mark) (ha : a.1 ∈ S)
    (y : ↥S → A) := m a.2.2 (y ⟨a.1,ha⟩)

theorem original [Nonempty A] (hc : Consistent U s n) (g : Entry.Output A (Y a) → Direction) :
    (Q₀).law (report T₀ (raw K Y m U s n x a*g)) =
      (Q₀).law ((fun y => C (marker m a ha y) * normalizer K Y m U s n x a) * report T₀ g) := by
  rw [law_single,law_mark]
  refine sum_congr rfl fun o _ => congrArg (· * g o) ?_
  have h₁ : G (fun y => (T₀).prob y o) = G (marginal K Y a o) :=
    same_test hc _ _ (fun _ => rfl)
  have h₂ : G (fun y => (T₀).prob y o * marker m a ha y) = G (marked K Y m a o) :=
    same_test hc _ _ (fun _ => rfl)
  have h₀ : 0 < (Q₀).charge T₀ o := sum_pos
    (fun y _ => mul_pos ((Q₀).positive y) (UniqueCFT.Report.Law.positive _ o)) univ_nonempty
  rw [Model.charge,table_mass,h₁] at h₀
  rw [table_raw,table_raw,h₁,h₂]
  exact raw_cancel K Y m U s n x a o h₀.ne'

variable (hi : ∀ i : Index w, Entry.support K (Y (w.get i)) ⊆ S)
local notation "T₁" => fun i : Index w => Entry.sample K (Y (w.get i)) (hi i)

theorem replacement [Nonempty A] (hc : Consistent U s n) {c B : ℝ}
    (h : Directional P G x k r C₀ δ c B j) (i : Index w) (hp' : (w.get i).1 ∈ S)
    (f : Survey.Output Y w A i → Direction) (hf : ∀ o, testNorm k r (f o) ≤ 1) :
    let v := normalizer K Y m U s n x (w.get i)
    let y := forecast K Y m U s n x (w.get i) k r C₀ δ
    testNorm k r ((Q₀).law ((fun z => C (marker m (w.get i) hp' z)*v) * report (T₁ i) f) -
      (Q₀).law (report (T₁ i) (y*f))) ≤ exp (-c*j)*defect k B := by
  intro v y
  rw [← original K Y m x (w.get i) hb (hi i) hp' hc f]
  have hh := test K Y m x w hb hi hc h i f hf
  simp only [Model.law,report,Pi.mul_apply,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
