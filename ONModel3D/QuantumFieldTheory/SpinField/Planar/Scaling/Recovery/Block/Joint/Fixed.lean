module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Fixed.Mapped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-! On each fixed magnetic record, convergence of the readings on a
coupling implies convergence of their predictions. The limiting
response may retain extra randomness beyond the magnetic field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
open Cell (read mean)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {D : Set (Point 2)} {b : ℕ → Cut} {W : ℕ → Ω → ℝ} {Y : Ξ → ℝ}

theorem fixed (hS : IsRawField S) (hb : Block.Generates D μ b)
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hw : ∀ n, Measurable (W n)) (hW : ∀ n σ, W n σ ∈ Set.Icc (0:ℝ) 1)
    (hy : Measurable Y) (hY : ∀ ξ, Y ξ ∈ Set.Icc (0:ℝ) 1)
    (hc : Tendsto (fun n => ∫ ξ, |W n (π n ξ) - Y ξ| ∂ρ) atTop (𝓝 0))
    (j : ℕ) :
    Tendsto (fun n => ∫ ξ, |mean ν b j (field S z (a n)) (W n)
      (read b j (field S z (a n) (π n ξ))) -
      (ρ[Y | MeasurableSpace.comap (read b j ∘ G) inferInstance]) ξ| ∂ρ) atTop (𝓝 0) := by
  let L (n) := field S z (a n)
  let V (n) := W n ∘ π n
  have hL (n) : Measurable (L n) := (lattice_scaled hS z (a n)).1
  have hv (n) : Measurable (V n) := (hw n).comp (hp n)
  have hV (n x) : V n x ∈ Set.Icc (0:ℝ) 1 := hW n _
  have hi : Integrable Y ρ := Integrable.of_bound hy.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_of_nonneg (hY x).1).trans_le (hY x).2)
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨w,hw',hw''⟩ := ((Fixed.in_measure hv hV hy hY hc).comp hs).exists_seq_tendsto_ae
  obtain ⟨v,hv',hv''⟩ := Union.Coupling.extract
    (F := fun n => L (s (w n)) ∘ π (s (w n))) hG hg hb
    (fun i => (ht _).comp (hs.comp hw'.tendsto_atTop)) j
  let k (n) := s (w (v n))
  refine ⟨w ∘ v,Fixed.along (r := fun n => read b j ∘ L (k n) ∘ π (k n))
    (V := fun n => V (k n)) (c := fun n => mean ν b j (L (k n)) (W (k n)))
    (fun n => (Cell.measurable_read b j).comp ((hL _).comp (hp _)))
    ((Cell.measurable_read b j).comp hG) hv'' (fun n => hv _) (fun n => hV _) hi
    (hw''.mono fun _ h => h.comp hv'.tendsto_atTop)
    (fun n => Fixed.mapped (hp _) (hl _) (hL _) (hw _) b j)
    (fun n => Cell.mean_mem ν b j _ (hW _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
