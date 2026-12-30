module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Formula
import Mathlib.Tactic.Linarith

/-! Finite one-sided expansion of the actual energy table. All
ordinary and conditional readings on the left use their original
algebras. On the right only the two disks and the two shortest
averaged arcs remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Real
open Physical (arc core hull north south first last)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {n k l : ℕ} {s t a b κ : ℝ} {E F : Set ℂ} {f : Set ℂ → ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Corner (Rotations rotateSphere)
open Corner.Shape (reading_fixed)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {ξ : ℝ → H} {x Ω : H}
    {z : ℝ × ℝ} {T : ℝ}

open Loop (patch)
open Loop.Ratio (radius)

open UniqueCFT.Entropy.Pulse (planeNet)

variable [TopologicalSpace.SeparableSpace H]
    {ι : Type*} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {g : Finset (Finset ι) → ℝ}

theorem Mesh.slice (m : Mesh (Table.net G z) (ξ T) G.vacuum (radius z) a D g)
    (hg : Rotations G ξ) (hz : z ∈ patch) (hn : 0 < n)
    (hc : Clear n a) (hd : Displays (radius z) n D) (he : ExactAt (Table.net G z) (radius z) n) :
    let u := value (Table.net G z) (ξ T) G.vacuum (radius z) a D g
    Table.poleEnergy G (ξ T) z =
      Table.pole (u (core (radius z))) (u (hull (radius z))) (arcMean n u (radius z)) := by
  let κ := radius z
  let u := value (Table.net G z) (ξ T) G.vacuum κ a D g
  have hs := stable hg hz T
  have h₁ := m.average_corner hn hc hd he hs (.inl true)
  change Form.corner (Table.net G z) (Physical.outer κ) (Physical.inner κ) (ξ T) G.vacuum =
    Reading.corner (average n u) (Physical.outer κ) (Physical.inner κ) at h₁
  have h₂ := m.average_joint hn hc hd he hs
  have h₃ := m.caps hd.core hd.hull he.caps
  have hv := Reading.pole hn m.ratio u
  dsimp only [Table.poleEnergy]
  have hl : Table.net G z (core κ) = Table.lower G z := by
    rw [Table.net,placed,Table.core_eq hz]
    rfl
  have hu : Table.net G z (hull κ) = Table.upper G z := by
    rw [Table.net,placed,Table.hull_eq hz]
    rfl
  rw [← hl,← hu,m.tested.unit,one_pow,one_mul]
  dsimp only at h₃
  dsimp only [u,κ] at hv h₁
  linarith only [hv,h₁,h₂,h₃]

theorem Mesh.decomposition (m : Mesh (Table.net G z) (ξ T) G.vacuum (radius z) a D g)
    (hg : Rotations G ξ) (hz : z ∈ patch) (hn : 0 < n)
    (hc : Clear n a) (hd : Displays (radius z) n D) (he : ExactAt (Table.net G z) (radius z) n) :
    let u := value (Table.net G z) (ξ T) G.vacuum (radius z) a D g
    Table.table G (ξ T) z n =
      Table.ends (u (core (radius z))) (u (hull (radius z))) (arcMean n u (radius z))
        (Loop.arc n) := by
  dsimp only
  rw [Table.table,← Table.cancel _ _ _ hn]
  refine Table.congr _ _ _ _ n (m.slice hg hz hn hc hd he) ?_
  intro k hk ht
  let i : Slot n := ⟨k,Finset.mem_Ioc.mpr ⟨hk,by omega⟩⟩
  exact (m.average_corner hn hc hd he (stable hg hz T) (.inr i)).trans (Reading.slot hn ht m.ratio _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
