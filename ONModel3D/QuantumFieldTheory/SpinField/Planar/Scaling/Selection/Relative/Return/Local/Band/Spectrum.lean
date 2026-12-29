module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Factor

/-! Every finite radial band admits a single collection of commuting
formal projections. Indexing by actual energy keeps distinct summands
orthogonal even when their multiplicities are greater than one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period.Mark.Shift (lift_level)
open Letter.Center (reading)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "I" => EnergyIndex v T d

open Finset

def levels (v : Model Q Δ m A) (T : ℝ) := univ.image (modeDegree v T)

theorem level_mem (i : I) : d ∈ levels v T :=
  mem_image.mpr ⟨i.val,mem_univ _,i.property⟩

theorem level_range (h : d ∈ levels v T) : d ∈ Set.Icc (0:ℝ) T := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact modeDegree_range v T i

structure Spectrum (s : Setup v r) (T : ℝ) where
  cutoff : 3 ≤ T
  inside : Inner v T
  outside : Outer v T
  layer : ∀ d : ℝ, Frame s T d
  dual : ∀ d, Rows (layer d)

theorem spectrum (s : Setup v r) (hT : 3 ≤ T) (ho : Outer v T) (hi : Inner v T) :
    Nonempty (Spectrum s T) := by
  have h (d : ℝ) : ∃ z : Frame s T d, Nonempty (Rows z) := by
    by_cases hd : d ≤ T
    · exact projections s hT ho hi d hd
    have : IsEmpty (EnergyIndex v T d) :=
      ⟨fun i => hd (level_range (level_mem i)).2⟩
    exact ⟨⟨isEmptyElim,0,isEmptyElim,isEmptyElim,isEmptyElim,isEmptyElim⟩,
      ⟨⟨isEmptyElim,isEmptyElim,isEmptyElim,isEmptyElim⟩⟩⟩
  choose z hz using h
  exact ⟨⟨hT,hi,ho,z,fun d => (hz d).some⟩⟩

namespace Spectrum

variable (V : Spectrum s T)

def low : Module.End R Test := ∑ d ∈ levels v T, (V.dual d).operator

def high : Module.End R Test := 1 - V.low

theorem low_apply (x : Test) : V.low x =
    ∑ d ∈ levels v T, ∑ i, (V.dual d).row i x • (V.layer d).column i := by
  simp only [low,LinearMap.sum_apply,Rows.apply]

theorem high_apply (x : Test) : V.high x = x - V.low x := rfl

theorem low_read (i : I) (x : Test) :
    (V.dual d).row i (V.low x) = (V.dual d).row i x := by
  rw [low,LinearMap.sum_apply,map_sum,sum_eq_single_of_mem d (level_mem i)]
  · exact (V.dual d).read_project i x
  intro e _ hne
  rw [Rows.apply,map_sum]
  exact sum_eq_zero fun j _ => by
    rw [map_smul,smul_eq_mul,(V.dual d).distinct (V.layer e) (Ne.symm hne),mul_zero]

theorem high_read (i : I) (x : Test) : (V.dual d).row i (V.high x) = 0 := by
  rw [high_apply,map_sub,low_read,sub_self]

theorem low_zero {x : Test} (h : ∀ e (i : EnergyIndex v T e), (V.dual e).row i x = 0) :
    V.low x = 0 := by
  rw [low_apply]
  refine sum_eq_zero fun e _ => sum_eq_zero fun i _ => ?_
  rw [h]
  exact zero_smul R ((V.layer e).column i)

theorem low_high (x : Test) : V.low (V.high x) = 0 :=
  V.low_zero (fun _ i => V.high_read i x)

theorem high_idem (x : Test) : V.high (V.high x) = V.high x := by
  rw [high_apply,low_high,sub_zero]

theorem high_base (x : Test) : readings v T (term 0 (V.high x)) = 0 := by
  funext i
  let d := modeDegree v T i
  let j : EnergyIndex v T d := ⟨i,rfl⟩
  change energyReadings v T (term 0 (V.high x)) j = 0
  rw [← (V.dual d).base j,V.high_read,map_zero]

end Spectrum
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
