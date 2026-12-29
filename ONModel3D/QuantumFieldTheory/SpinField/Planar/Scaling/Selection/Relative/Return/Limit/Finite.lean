module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Exhaustion

/-! Input the bound on the exact finite zero layer, exhaust the layer
at each mesh, then send the mesh to zero at the fixed physical radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Recovery (Cut)
open Recovery.Cell (Row information information_eq)
open Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane
open Selection.Letter.Packet.Field.Plane.Vertex
  (ProbabilityRow predictedRow quarterAperture rowDistance)
open scoped ENNReal Topology

local notation "Ω" => SpinConfiguration 2

theorem limit_finite_prediction {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {D : Set (Point 2)} {c : ℕ → Cut} (hc : Recovery.Block.Generates D μ c) (j : ℕ)
    {x : Point 2} {r : Spacing} {C b ε κ q : ℝ}
    (hC : 0 ≤ C) (hb : 0 < b) (hr : r.val ≤ b) (hq : 1 ≤ q) (hκ : 1+κ ≤ (1+ε)/q)
    (hR : ∀ᶠ n in atTop, ∀ᶠ m in atTop, lpNorm (fun σ =>
      rowDistance (predictedRow ν.toMeasure
        (information (Stiffness.Markov.level 0 0 ∩ (box m : Set Site)))
        (meshBin S z (a n) c j) σ)
        (predictedRow ν.toMeasure
          (information (record (holeCenter (a n) x) ⌊r.val/(a n).val⌋₊ (box m) : Set Site))
          (meshBin S z (a n) c j) σ)) 2 ν.toMeasure ≤ C*(r.val/b)^(1+ε)) :
    ∃ f : Field 2 → Row j → ℝ, (∀ᵐ ω ∂μ.toMeasure, ProbabilityRow (f ω)) ∧
      (∀ i, AEStronglyMeasurable[info Recovery.Plane.future] (fun ω => f ω i) μ.toMeasure) ∧
      (∀ i, AEStronglyMeasurable[info (remote x (quarterAperture r))]
        (fun ω => f ω i) μ.toMeasure) ∧
      lpNorm (fun ω => rowDistance (predictedRow μ.toMeasure zeroRecord (bin c j) ω) (f ω))
        (ENNReal.ofReal (2*q)) μ.toMeasure ≤ (2*C^(1/q)/b^(1+κ))*r.val^(1+κ) := by
  apply limit_bin_prediction hν hS ha hl hn hc j hC hb hr hq hκ
    (fun n => holeRecord_face (a n) r x) (eventually_holeRecord_exterior ha r x)
  filter_upwards [hR] with n hbound
  have hprob : ∀ᵐ σ ∂ν.toMeasure, ProbabilityRow (meshBin S z (a n) c j σ) :=
    .of_forall fun _ => bin_probability c j _
  have hm (i : Row j) : AEStronglyMeasurable (fun σ => meshBin S z (a n) c j σ i) ν.toMeasure :=
    (Recovery.Cell.measurable_row c j (lattice_scaled hS z (a n)).1
      (fun v => if v = i then 1 else 0)).aestronglyMeasurable
  have hlim := exhaust_record_bound hprob hm
    (U := Stiffness.Markov.level 0 0) (V := holeRecord (a n) r x) (R := C*(r.val/b)^(1+ε)) ?_
  · rwa [information_eq] at hlim
  · filter_upwards [hbound] with m hm
    simpa only [record_eq_inter, Set.inter_comm (box m : Set Site)] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
