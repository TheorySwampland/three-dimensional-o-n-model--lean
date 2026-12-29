module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Seal.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Erase
import Mathlib.Tactic.Ring

/-! After the hidden spins are integrated out, the conditional
expectation of one weighted product is a single row. Its outer
factor sees only the finite layer outside the hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Surface (InRegion inRegion_of_gibbs updates_iff)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2
local notation "Law" => ProbabilityMeasure (SpinConfiguration 2)

variable {ν π : Law} {A B D : Finset Site}

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {o : Site} {t h m : ℕ} {Y : Finset Site}

local notation "I" => core o t
local notation "J" => planeRecord o t
local notation "U" => wall o (8*t)
local notation "W" => wall o (24*t)
local notation "M" => hidden o t
local notation "D₀" => ring o t
local notation "V" => exteriorRecord o t h m Y
local notation "π₀" => Recovery.Block.Compact.Cut.law (collar o t)

open Recovery.Cell (information)
local notation "X" => planeBox m
local notation "Z" => Return.record o h (box m)

theorem erased_row (hν : IsFreeBoundaryState betaChi ν) (r : RecordRegion o t h m Y)
    {ι : Type} {w : ι → Ω → ℝ} {u : Ω → ℝ} {v : ι → Ω → ℝ}
    (hw : ∀ i, Bounded (w i)) (hd : ∀ i, DependsOn (w i) ((I ∪ V : Finset Site) : Set Site))
    (hu : Bounded u) (hv : ∀ i, Bounded (v i))
    (hli : DependsOn u ((I ∪ J : Finset Site) : Set Site))
    (hro : ∀ i, DependsOn (v i) (V : Set Site))
    (he : ∀ i σ, w i σ * density ν (I ∪ V) σ = u σ * v i σ) :
    ∃ (a : Ω → ℝ) (b : ι → Ω → ℝ), Bounded a ∧ (∀ i, Bounded (b i)) ∧
      (∀ i, DependsOn (b i) (Z : Set Site)) ∧
      ∀ i, ν.toMeasure[w i | information (X : Set Site)] =ᵐ[ν.toMeasure]
        fun σ => a σ * b i σ := by
  let S := (I ∪ V) \ X
  let a (σ : Ω) := erase S u σ * (density ν X σ)⁻¹
  let b (i : ι) := erase S (v i)
  have hi : Disjoint ((I ∪ J) ∩ S) (V ∩ S) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hz,hs⟩ := mem_inter.mp hx
    have hj := (mem_union.mp hz).resolve_left fun hc =>
      disjoint_left.mp r.core_disjoint hc (mem_inter.mp hy).1
    exact (mem_sdiff.mp hs).2 (r.record_on_plane (r.plane_recorded hj))
  have hsub : V \ S ⊆ Z := by
    intro x hx
    obtain ⟨hv,hnot⟩ := mem_sdiff.mp hx
    exact r.outside_plane_recorded (mem_inter.mpr
      ⟨hv,Classical.byContradiction fun h => hnot (mem_sdiff.mpr ⟨mem_union_right _ hv,h⟩)⟩)
  refine ⟨a,b,(erase_bounded S hu).mul (reciprocal_bounded ν X),
    fun i => erase_bounded S (hv i),
    fun i => (erase_depends S (hro i)).mono (coe_subset.mpr hsub),?_⟩
  intro i
  refine (erase_condExp hν r.plane_covered (hw i) (hd i)).trans ?_
  have hF : (fun σ => w i σ * density ν (I ∪ V) σ) = fun σ => u σ * v i σ :=
    funext (he i)
  refine .of_forall fun σ => ?_
  show erase S (fun ω => w i ω * density ν (I ∪ V) ω) σ / density ν X σ = a σ * b i σ
  rw [hF,erase_mul S hu (hv i) hli (hro i) hi]
  unfold a b
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
