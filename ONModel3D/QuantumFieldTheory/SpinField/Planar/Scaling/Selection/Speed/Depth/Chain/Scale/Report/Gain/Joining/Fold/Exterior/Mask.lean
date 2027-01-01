module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Barrier
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Replace the omitted letters with independent draws, preserving the physical report everywhere outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {m n N L k : ℕ} {D U : Finset Site}
    {P : Sensor A 0 L} {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}

def mask (D : Finset Site) (i : Site) (x : A) : Option A :=
  if i ∈ D then none else some x

def channel (P : Sensor A 0 L) (D : Finset Site) (i : Site) : Level A A where
  prob x y := if i ∈ D then (P.read (Stress.Fixed.exterior 0) i).mass y else output id x y
  nonneg x y := by
    split
    · exact ((P.read _ _).positive _).le
    unfold output
    split <;> norm_num
  total x := by
    by_cases hi : i ∈ D
    · simp only [ite_eq_left hi,(P.read (Stress.Fixed.exterior 0) i).total]
    simp [hi,output]
  reached y := by
    refine ⟨y,?_⟩
    split
    · exact (P.read _ _).positive _
    simp [output]

def padding (P : Sensor A 0 L) (D : Finset Site) : Padding (mask D) (channel P D) where
  decode _ y := y
  recover i x y h := by
    by_cases hi : i ∈ D
    · simp [mask,hi]
    have he : x = y := by
      by_contra hxy
      simp [channel,hi,output,hxy] at h
    rw [he]
  depends i x y he := by
    by_cases hi : i ∈ D
    · simp [channel,hi]
    simp [mask,hi] at he
    rw [he]

theorem read_channel {i : Site} (hi : i ∉ D) (P : Sensor A 0 L) (σ : Ω) :
    (Ladder.through P (channel P D)).read σ i = P.read σ i := by
  apply UniqueCFT.Report.Law.ext
  funext x
  simp [Ladder.through,channel,hi,output]

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem small_channel (hD : D ⊆ box (n/4)) (hn : 32 ≤ n)
    (hP : P.Small n (domain n) δ) :
    (Ladder.through P (channel P D)).Small n (domain n \ box (n/2)) δ := by
  have he : (Ladder.through P (channel P D)).Close P (domain n \ box (n/2)) 0 := by
    intro v hv i hi
    have h : i ∉ D := by
      intro hh
      refine (mem_sdiff.mp hv).2 (Critical.mem_box_norm.mpr ?_)
      have hx := Critical.mem_box_norm.mp (hD hh)
      have hy := (Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box v i 3).mp hi
      have hz : ((n/4:ℕ):ℝ) + 3 ≤ ((n/2:ℕ):ℝ) := by
        exact_mod_cast (show n/4 + 3 ≤ n/2 by omega)
      have ht := norm_le_norm_sub_add v i
      rw [norm_sub_rev] at ht
      push_cast at hy
      linarith only [ht,hx,hy,hz]
    simp [Sensor.distance,read_channel h]
  have ht := he.small le_rfl (n := n) (ε := δ) (fun i hi => hP i (mem_sdiff.mp hi).1)
  simpa using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
