module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Origin
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.RingTheory.Noetherian.Basic

/-! A finite list of sample words determines every reading on a finite radial band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {W : Ultrafilter ℕ} {l : ℕ → Observable → ℝ} {x y : Magnetic r.K Δ}


theorem spanning_words {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (f : Word → E) :
    ∃ (B : Finset V) (w : B → Word), ∀ a, ∃ c : B → ℝ, f a - combine w c f ∈ Vᗮ := by
  let p := V.orthogonalProjectionOnto
  obtain ⟨B,hB,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := ℝ) (Set.range (p ∘ f))).mp (IsNoetherian.noetherian _)
  have h : ∀ i : B, ∃ w : Word, p (f w) = i.val := fun i => hB i.property
  choose w hw using h
  refine ⟨B,w,fun a => ?_⟩
  have hfa : p (f a) ∈ Submodule.span ℝ (B : Set V) := by
    rw [← he]
    exact Submodule.subset_span (Set.mem_range_self (f := p ∘ f) a)
  obtain ⟨c,hc⟩ := Submodule.mem_span_finset'.mp hfa
  refine ⟨c,Submodule.orthogonalProjectionOnto_eq_zero_iff.mp ?_⟩
  change p (f a - combine w c f) = 0
  simp only [combine,map_sub,map_sum,map_smul,hw,hc,sub_self]

theorem finite_samples {ι : Type} [Fintype ι]
    (hW : (W : Filter ℕ) ≤ atTop) (hx : m.Represents r l W x) (w : ι → Word) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ j, Tendsto
      (fun i => l (v i) (m.sample r (w j) (m.round (w j)) (v i))) atTop
      (𝓝 ⟪x,vector (magneticExtension r.K) Δ (w j)⟫_ℝ) := by
  let f := fun i j => l i (m.sample r (w j) (m.round (w j)) i)
  let y := fun j => ⟪x,vector (magneticExtension r.K) Δ (w j)⟫_ℝ
  have ht : Tendsto f W (𝓝 y) := tendsto_pi_nhds.mpr fun j => hx _ _ (m.tracks_round (w j))
  obtain ⟨v,hv,ht'⟩ := (ht.mapClusterPt.mono hW).tendsto_subseq
  exact ⟨v,hv,tendsto_pi_nhds.mp ht'⟩

def reindex {v : ℕ → ℕ} (hv : StrictMono v) : Scale S Q Δ :=
  ⟨m.raw,m.hs,m.b ∘ v,m.a ∘ v,m.z ∘ v,m.u ∘ v,fun i => m.pos (v i),m.realization hv,
    m.width.comp hv.tendsto_atTop⟩

/-- All moving samples converge along the sequence itself. -/
def Limit (l : ℕ → Observable → ℝ) (x : Magnetic r.K Δ) : Prop :=
  ∀ (a : Word) (z : ℕ → Fin a.length → Site), m.Tracks a z →
    Tendsto (fun i => l i (m.sample r a z i)) atTop
      (𝓝 ⟪x,vector (magneticExtension r.K) Δ a⟫_ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
end
