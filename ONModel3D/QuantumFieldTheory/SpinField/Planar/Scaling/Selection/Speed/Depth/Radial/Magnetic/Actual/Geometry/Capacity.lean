module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry.Covered
import Mathlib.Tactic.Linarith

/-! A distance ceiling on the outer interval passes to smaller
intervals centered at moving positions. No growth hypothesis on
the displaced detector scale is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry

open Filter MeasureTheory Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (Track layers)
open Chain.Scale.Report.Gain.Temporal (Realized)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Meet (PositiveScale window depth)
open Real (exp)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε κ : ℝ}
    {l₀ l : Filter ℕ} {w J α : ℕ → ℝ} {y : ℕ → Letters A} {v : Letters A}
    {R S a : ℕ → ℕ}

def Fits (ν : ProbabilityMeasure (SpinConfiguration 2)) (hc : Meet.Mixing.Interior K)
    (y : ℕ → Letters A) (ε : ℝ) (L : ℕ) (J : ℕ → ℝ) (s r : ℕ) : Prop :=
  4*(r:ℝ)+2 ≤ J s ∧ Covered ν hc y ε L s r

variable {s r t : ℕ} {j : ℤ}

theorem Covered.slide (h : Covered ν hc y ε L s r) (hs : r ≤ s)
    (hj : j.natAbs+t ≤ r) : Covered ν hc y ε L (move j s) t := by
  have he (k : ℤ) : layers y (move j s) k = layers y s (j+k) := by
    unfold layers move
    congr 1
    omega
  intro k hk
  rw [he,he,← add_assoc]
  obtain ⟨hp,hr⟩ := h (j+k) (by omega)
  exact ⟨hp,fun n hn => hr n (by omega)⟩

theorem Fits.slide (h : Fits ν hc y ε L J s r) (hs : r ≤ s)
    (hJ : ∀ i j, J i ≤ (Nat.dist i j:ℝ) + J j) (hj : j.natAbs+t ≤ r) :
    t ≤ move j s ∧ Fits ν hc y ε L J (move j s) t := by
  refine ⟨by unfold move; omega,?_,h.2.slide hs hj⟩
  have hd : Nat.dist s (move j s) + t ≤ r := by unfold Nat.dist move; omega
  have hd' : (Nat.dist s (move j s):ℝ) + t ≤ r := by exact_mod_cast hd
  linarith only [hd',h.1,hJ s (move j s),Nat.cast_nonneg (α := ℝ) (Nat.dist s (move j s))]

open Chain.Scale.Report.Gain.Interior (Available)

theorem fits_depth (hw : PositiveScale l₀ w) (hJ : Common l₀ w J)
    (hv : Available ν hc ε l₀ w (layers y)) (ht : Track l₀ w K v (layers y) κ) (L T : ℕ) :
    ∀ᶠ s in l₀, depth w T s ≤ s ∧ Fits ν hc y ε L J s (depth w T s) := by
  have hh := (hJ.room.const_mul_left (4*((T:ℝ)+1)+2)).bound one_pos
  filter_upwards [hw.upper_depth T,hw.large,hJ.nonneg,hh,covered_depth hw hv ht L T,
    hJ.within (fun _ => True) (Eventually.of_forall fun _ => trivial)] with s ht' h₁ hn h hcov hle
  rw [Real.norm_of_nonneg hn,one_mul] at h
  have h₂ : 4*(depth w T s:ℝ)+2 ≤ J s := by
    linarith only [ht',h₁,(le_abs_self _).trans h]
  refine ⟨(Nat.cast_le (α := ℝ)).mp ?_,h₂,hcov⟩
  have h₃ := hle.trans (Nat.cast_le.mpr (reach_le_index _ _))
  linarith only [h₂,h₃,Nat.cast_nonneg (α := ℝ) (depth w T s)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry
end
