module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Terminal

/-! Any fixed number of block updates started on a visit of a
scale-invariant magnetic cluster admits a single terminal magnetic
row. This statement uses the entire visit filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart

open MeasureTheory Filter Critical Critical.Interaction NonGaussian Scaling Layer.Match Layer.Band
open Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Piece (Row)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p ψ : RealTest}
    {μ : FieldLaw 2} {Δ : ℝ} {l : Filter ℕ} {L : ℕ → ℕ} {m : ℕ}

theorem limits (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hd : Scales μ Δ)
    (ht : Tendsto L l atTop)
    (hl : Tendsto (fun k => law ν S (probeUnit ν S p) (Bump.mesh (L k))) l (𝓝 μ))
    (m : ℕ) :
    ∃ c : Spacing, HasFieldLimit l (fun k => law ν S (Pack.boxUnit hν)
      (Bump.mesh (combine m (L k)))) (μ.map (fun ω => c.val • ω)) ∧
    Tendsto (fun k => Stair.multiplier ν m (L k) ((width m:ℝ)^Δ)) l (𝓝 1) := by
  obtain ⟨c,hc⟩ := Letter.Unit.visits hν hS hp hμ hd
  have ha : Tendsto id (map L l) atTop := by rwa [tendsto_map'_iff,Function.id_comp]
  have hb : Tendsto (fun k => law ν S (probeUnit ν S p) (Bump.mesh k)) (map L l) (𝓝 μ) :=
    tendsto_map'_iff.mpr hl
  have hu := (hc ha hb m 1).1
  have hm : Tendsto L l (map L l) := tendsto_map
  refine ⟨c,⟨hu.1.comp hm,fun n f => ?_⟩,(hc ha hb m 0).2.comp hm⟩
  obtain ⟨hi,hj,hv⟩ := hu.2 n f
  exact ⟨hi,fun k => hj (L k),hv.comp hm⟩

variable {A : Type} [Fintype A] [MeasurableSpace A] {q r : ℕ} {f : Row q r → RealTest}
    {R : Tag.Vector (Row q r) → Law A} {e : Tag.Gain} {ε d : ℝ}
    (h : Tag.Fits ν ε f R e d) (freq : ℝ)
    (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))

theorem visit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hd : Scales μ Δ)
    (ht : Tendsto L l atTop)
    (hl : Tendsto (fun k => law ν S (probeUnit ν S p) (Bump.mesh (L k))) l (𝓝 μ))
    (hψ : Stair.Interior ψ) (n : ℕ) (b : Fin 2) :
    ∃ X : Sphere.Row, Sphere.Visit ν S l (fun k => combine (extent m n) (L k))
      (fun k => Tag.average
        (Tree.iterate K (Tag.ideal ν ψ f R h.continuous e freq (L k)) n).output b) X := by
  obtain ⟨_,hh,ha⟩ := limits hν hS hp hμ hd ht hl (extent m n)
  obtain ⟨C,hT⟩ := h.channel_stable freq
  have hf (i : Option (Row q r) × Fin 2) : Stair.Interior (Tag.menu ψ f i) :=
    Tag.tests_zero hψ h.zero i.1
  exact ⟨_,terminal Prod.snd hT (Tree.power K n) b hν hS hf hh ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart
