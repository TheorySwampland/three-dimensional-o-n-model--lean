module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cross.Row

/-! The lattice and field binnings use the same tests, thresholds and
indicators. The deleted row conditions that binning on observed sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Recovery (Cut location)
open Recovery.Cell (Row read information information_eq information_le)
open Recovery.Block.Placement (outside)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Magnetic (info info_mono)
open Selection.Letter.Packet.Field.Plane
open Selection.Letter.Packet.Field.Plane.Vertex
  (ProbabilityRow predictedRow predicted_simplex quarterAperture rowDistance)
open scoped ENNReal Topology

def bin (c : ℕ → Cut) (j : ℕ) (ω : Field 2) (i : Row j) : ℝ :=
  if read c j ω = i then 1 else 0

theorem bin_probability (c : ℕ → Cut) (j : ℕ) (ω : Field 2) : ProbabilityRow (bin c j ω) :=
  ⟨fun i => by by_cases h : read c j ω = i <;> simp [bin,h],by classical simp [bin]⟩

theorem bin_readable {D E : Set (Point 2)} {μ : FieldLaw 2} {c : ℕ → Cut}
    (hc : Recovery.Block.Generates D μ c) (hDE : D ⊆ E) (j : ℕ) (i : Row j) :
    AEStronglyMeasurable[info E] (fun ω => bin c j ω i) μ.toMeasure :=
  (((measurable_of_finite (fun v : Row j => if v = i then (1:ℝ) else 0)).comp
    (Recovery.Block.Union.Extend.local_read hc j)).stronglyMeasurable.aestronglyMeasurable).mono
    (info_mono hDE)

local notation "Ω" => SpinConfiguration 2

def meshBin (S : LatticeFamily) (z : Spacing → Spacing) (a : Spacing)
    (c : ℕ → Cut) (j : ℕ) (σ : Ω) : Row j → ℝ :=
  bin c j (Recovery.Strong.Mesh.field S z a σ)

theorem limit_bin_prediction {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {D : Set (Point 2)} {c : ℕ → Cut} (hc : Recovery.Block.Generates D μ c) (j : ℕ)
    {x : Point 2} {r : Spacing} {C b ε κ q : ℝ}
    (hC : 0 ≤ C) (hb : 0 < b) (hr : r.val ≤ b) (hq : 1 ≤ q) (hκ : 1+κ ≤ (1+ε)/q)
    {T : ℕ → Set Site} (hface : ∀ n, T n ⊆ StatisticalMechanics.Stiffness.Markov.level 0 0)
    (hext : ∀ᶠ n in atTop, T n ⊆ location (a n) ⁻¹'
      outside (fun k => x k-r.val/2) (fun k => x k+r.val/2))
    (hR : ∀ᶠ n in atTop, lpNorm (fun σ =>
      rowDistance (predictedRow ν.toMeasure Recovery.Plane.face (meshBin S z (a n) c j) σ)
        (predictedRow ν.toMeasure (information (T n)) (meshBin S z (a n) c j) σ)) 2 ν.toMeasure
      ≤ C*(r.val/b)^(1+ε)) :
    ∃ f : Field 2 → Row j → ℝ, (∀ᵐ ω ∂μ.toMeasure, ProbabilityRow (f ω)) ∧
      (∀ i, AEStronglyMeasurable[info Recovery.Plane.future] (fun ω => f ω i) μ.toMeasure) ∧
      (∀ i, AEStronglyMeasurable[info (remote x (quarterAperture r))]
        (fun ω => f ω i) μ.toMeasure) ∧
      lpNorm (fun ω => rowDistance (predictedRow μ.toMeasure zeroRecord (bin c j) ω) (f ω))
        (ENNReal.ofReal (2*q)) μ.toMeasure ≤ (2*C^(1/q)/b^(1+κ))*r.val^(1+κ) := by
  obtain ⟨ρ,hρ,π,G,realization⟩ := Recovery.Plane.exists_realization hS hl
  let := hρ
  let A₀ n := meshBin S z (a n) c j
  let E n := location (a n) ⁻¹' outside (fun k => x k-r.val/2) (fun k => x k+r.val/2)
  let U n := T n ∩ E n
  let B n := predictedRow ν.toMeasure (information (U n)) (A₀ n)
  let indicator (i v : Row j) : ℝ := if v = i then 1 else 0
  have hA (i : Row j) : MemLp (fun ω => bin c j ω i) 2 μ.toMeasure :=
    Recovery.Strong.Coupling.row_memLp μ.toMeasure c j (indicator i)
      (show Measurable (fun ω : Field 2 => ω) from measurable_id)
  have hA₀ (n : ℕ) (i : Row j) : MemLp (fun σ => A₀ n σ i) 2 ν.toMeasure :=
    Recovery.Strong.Coupling.row_memLp ν.toMeasure c j (indicator i) (realization.measurable n)
  have hmatch (i : Row j) : Square ρ (fun n ξ => A₀ n (π n ξ) i) (fun ξ => bin c j (G ξ) i) := by
    refine ⟨(hA i).comp_measurePreserving realization.field,
      fun n => (hA₀ n i).comp_measurePreserving (realization.mesh n),?_⟩
    exact Recovery.Block.Union.Coupling.row_of_tests
      (F := fun n => Recovery.Strong.Mesh.field S z (a n) ∘ π n)
      (fun n => (realization.measurable n).comp (realization.mesh n).measurable)
      realization.field.measurable realization.field.map_eq hc
      (fun k => realization.limit (c k).test) j (indicator i)
  have hB (n : ℕ) : ∀ᵐ σ ∂ν.toMeasure, ProbabilityRow (B n σ) :=
    predicted_simplex (information_le _) (.of_forall fun σ => bin_probability c j _) fun i =>
      (hA₀ n i).aestronglyMeasurable
  have hBlocal (n : ℕ) (i : Row j) :
      AEStronglyMeasurable[information (U n)] (fun σ => B n σ i) ν.toMeasure :=
    stronglyMeasurable_condExp.aestronglyMeasurable
  have hBface (n : ℕ) (i : Row j) :
      AEStronglyMeasurable[Recovery.Plane.face] (fun σ => B n σ i) ν.toMeasure := by
    apply (hBlocal n i).mono
    rw [information_eq]
    exact StatisticalMechanics.CenterPlane.observed_mono (Set.inter_subset_left.trans (hface n))
  have hBext (n : ℕ) (i : Row j) :
      AEStronglyMeasurable[information (E n)] (fun σ => B n σ i) ν.toMeasure := by
    apply (hBlocal n i).mono
    rw [information_eq,information_eq]
    exact StatisticalMechanics.CenterPlane.observed_mono Set.inter_subset_right
  have hcost : ∀ᶠ n in atTop, lpNorm (fun σ =>
      rowDistance (predictedRow ν.toMeasure Recovery.Plane.face (A₀ n) σ) (B n σ)) 2 ν.toMeasure
      ≤ C*(r.val/b)^(1+ε) := by
    filter_upwards [hext,hR] with n hsub hbound
    unfold B U
    rwa [Set.inter_eq_left.mpr hsub]
  exact limit_hole_prediction realization hν hS ha hl hn hC hb hr hq hκ
    (.of_forall (bin_probability c j)) hA hA₀ hmatch hB hBface hBext hcost

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
