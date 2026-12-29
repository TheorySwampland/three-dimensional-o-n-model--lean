module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Approximation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Weak

/-! Transfer the whole-row square bound from deleted lattice records to
a probability row measurable in the limiting exterior and on the plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Recovery.Cell (information information_le)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Magnetic (info info_le)
open Selection.Letter.Packet.Field.Plane
open Selection.Letter.Packet.Field.Plane.Vertex (ProbabilityRow predictedRow rowDistance)
open scoped ENNReal InnerProductSpace Topology

private theorem norm_rowDistance_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {A B A' B' : Ω → ι → ℝ}
    (hA : ∀ i, (fun ω => A ω i) =ᵐ[μ] fun ω => A' ω i)
    (hB : ∀ i, (fun ω => B ω i) =ᵐ[μ] fun ω => B' ω i) :
    lpNorm (fun ω => rowDistance (A ω) (B ω)) 2 μ =
      lpNorm (fun ω => rowDistance (A' ω) (B' ω)) 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [ae_all_iff.mpr hA,ae_all_iff.mpr hB] with ω ha hb
  exact congrArg₂ rowDistance (funext ha) (funext hb)

private theorem probability_norm {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {B : Ω → ι → ℝ} (hB : ∀ᵐ ω ∂μ, ProbabilityRow (B ω)) (i : ι) :
    ∀ᵐ ω ∂μ, ‖B ω i‖ ≤ 1 := by
  classical
  filter_upwards [hB] with ω hw
  rw [Real.norm_of_nonneg (hw.1 i),← hw.2]
  exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

local notation "Ω" => SpinConfiguration 2

set_option maxHeartbeats 750000 in
theorem limit_prediction {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    (r : Recovery.Plane.Realization ρ ν.toMeasure μ π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {D : Set (Point 2)} {L : ℕ → Set Site} (hmove : Recovery.Block.Unit.Moving D a L)
    {A : Field 2 → ι → ℝ} {A₀ B : ℕ → Ω → ι → ℝ}
    (hA : ∀ i, MemLp (fun ω => A ω i) 2 μ.toMeasure)
    (hA₀ : ∀ n i, MemLp (fun σ => A₀ n σ i) 2 ν.toMeasure)
    (hmatch : ∀ i, Square ρ (fun n ξ => A₀ n (π n ξ) i) (fun ξ => A (G ξ) i))
    (hB : ∀ n, ∀ᵐ σ ∂ν.toMeasure, ProbabilityRow (B n σ))
    (hBface : ∀ n i, AEStronglyMeasurable[Recovery.Plane.face] (fun σ => B n σ i) ν.toMeasure)
    (hBext : ∀ n i, AEStronglyMeasurable[information (L n)] (fun σ => B n σ i) ν.toMeasure)
    {R : ℝ} (hR : ∀ᶠ n in atTop, lpNorm (fun σ =>
      rowDistance (predictedRow ν.toMeasure Recovery.Plane.face (A₀ n) σ) (B n σ)) 2 ν.toMeasure ≤ R) :
    ∃ f : Field 2 → ι → ℝ, (∀ᵐ ω ∂μ.toMeasure, ProbabilityRow (f ω)) ∧
      (∀ i, AEStronglyMeasurable[zeroRecord] (fun ω => f ω i) μ.toMeasure) ∧
      (∀ i, AEStronglyMeasurable[info Recovery.Plane.future] (fun ω => f ω i) μ.toMeasure) ∧
      (∀ i, AEStronglyMeasurable[info D] (fun ω => f ω i) μ.toMeasure) ∧
      lpNorm (fun ω => rowDistance (predictedRow μ.toMeasure zeroRecord A ω) (f ω))
        2 μ.toMeasure ≤ R := by
  classical
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let p := predictedRow μ.toMeasure zeroRecord A
  let p₀ n := predictedRow ν.toMeasure Recovery.Plane.face (A₀ n)
  have hp (i : ι) : MemLp (fun ω => p ω i) 2 μ.toMeasure := (hA i).condExp one_le_two
  have hp₀ (n : ℕ) (i : ι) : MemLp (fun σ => p₀ n σ i) 2 ν.toMeasure :=
    (hA₀ n i).condExp one_le_two
  have hb (n : ℕ) (i : ι) : MemLp (fun σ => B n σ i) 2 ν.toMeasure :=
    MemLp.of_bound ((hBface n i).mono Recovery.Plane.face_le) 1 (probability_norm (hB n) i)
  let aLp (i : ι) := (hp i).toLp (fun ω => p ω i)
  let a₀Lp (n : ℕ) (i : ι) := (hp₀ n i).toLp (fun σ => p₀ n σ i)
  let bLp (n : ℕ) (i : ι) := (hb n i).toLp (fun σ => B n σ i)
  let J (n : ℕ) := Lp.compMeasurePreservingₗᵢ ℝ (π n) (r.mesh n) (p := 2) (E := ℝ)
  let T := Lp.compMeasurePreservingₗᵢ ℝ G r.field (p := 2) (E := ℝ)
  let back (n : ℕ) (i : ι) := J n (a₀Lp n i)
  let front (i : ι) := T (aLp i)
  let trial (n : ℕ) (i : ι) := J n (bLp n i)
  have hback (n : ℕ) (i : ι) : ⇑(back n i) =ᵐ[ρ] fun ξ => p₀ n (π n ξ) i :=
    (Lp.coeFn_compMeasurePreserving _ (r.mesh n)).trans
      ((r.mesh n).quasiMeasurePreserving.ae_eq_comp (hp₀ n i).coeFn_toLp)
  have hfront (i : ι) : ⇑(front i) =ᵐ[ρ] fun ξ => p (G ξ) i :=
    (Lp.coeFn_compMeasurePreserving _ r.field).trans
      (r.field.quasiMeasurePreserving.ae_eq_comp (hp i).coeFn_toLp)
  have htrial (n : ℕ) (i : ι) : ⇑(trial n i) =ᵐ[ρ] fun ξ => B n (π n ξ) i :=
    (Lp.coeFn_compMeasurePreserving _ (r.mesh n)).trans
      ((r.mesh n).quasiMeasurePreserving.ae_eq_comp (hb n i).coeFn_toLp)
  have hstrong : Tendsto back atTop (𝓝 front) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact square_tendsto (r.forecast hν hS ha hl hn (hA i) (fun n => hA₀ n i) (hmatch i))
      (fun n => hback n i) (hfront i)
  have haWeak : WeakLimit (u : Filter ℕ) back front :=
    fun F => (F.continuous.tendsto front).comp (hstrong.mono_left hu)
  have hbound (n : ℕ) (i : ι) : ‖trial n i‖ ≤ 1 := by
    have ht := (r.mesh n).quasiMeasurePreserving.ae (probability_norm (hB n) i)
    have hnorm : ∀ᵐ ξ ∂ρ, ‖trial n i ξ‖ ≤ 1 := by
      filter_upwards [ht,htrial n i] with ξ hb he
      rwa [he]
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one hnorm
  obtain ⟨b,hbWeak⟩ := exists_weak_row u trial (fun i => Eventually.of_forall (fun n => hbound n i))
  have hprob : ∀ᵐ ξ ∂ρ, ProbabilityRow (fun i => b i ξ) := by
    apply weak_probability hbWeak
    apply Eventually.of_forall
    intro n
    filter_upwards [(r.mesh n).quasiMeasurePreserving.ae (hB n),
      ae_all_iff.mpr (htrial n)] with ξ hb he
    rw [show (fun i => trial n i ξ) = B n (π n ξ) from funext he]
    exact hb
  have hd : ∀ᶠ n in (u : Filter ℕ), variation (back n - trial n) ≤ R := by
    filter_upwards [hu hR] with n hn
    have hm : AEStronglyMeasurable (fun σ => rowDistance (p₀ n σ) (B n σ)) ν.toMeasure := by
      unfold rowDistance
      apply Finset.aestronglyMeasurable_fun_sum
      intro i _
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        ((hp₀ n i).aestronglyMeasurable.sub (hb n i).aestronglyMeasurable).norm
    calc
      _ = lpNorm (fun ξ => rowDistance (p₀ n (π n ξ)) (B n (π n ξ))) 2 ρ :=
        (variation_eq _ _).trans (norm_rowDistance_eq (hback n) (htrial n))
      _ = lpNorm (fun σ => rowDistance (p₀ n σ) (B n σ)) 2 ν.toMeasure := by
        rw [← toReal_eLpNorm,← toReal_eLpNorm]
        exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hm (r.mesh n))
      _ ≤ R := hn
  obtain ⟨f,hf,hcost,havg⟩ := average_row r.field aLp b hprob (weak_variation haWeak hbWeak hd)
  have hread (i : ι) : AEStronglyMeasurable[zeroRecord] (f i) μ.toMeasure ∧
      AEStronglyMeasurable[info D] (f i) μ.toMeasure := by
    have hw : WeakLimit (u : Filter ℕ) (fun n => J n (bLp n i)) (b i) :=
      fun F => hbWeak (F.comp (.proj i))
    have hN := Eventually.of_forall (f := (u : Filter ℕ)) (fun n => hbound n i)
    have test (X : Lp ℝ 2 μ.toMeasure) :
        ∃ Z : ℕ → Ω → ℝ, (∀ n, MemLp (Z n) 2 ν.toMeasure) ∧
          Square ρ (fun n => Z n ∘ π n) (X ∘ G) := by
      obtain ⟨Z,hZ,hlim⟩ := Recovery.Separation.Boundary.Approximation.exists_sequence hS hl
        (fun n => (r.mesh n).measurable) (fun n => (r.mesh n).map_eq)
        r.field.measurable r.field.map_eq r.limit (Lp.memLp X)
      exact ⟨Z,hZ,(Lp.memLp X).comp_measurePreserving r.field,
        fun n => (hZ n).comp_measurePreserving (r.mesh n),hlim⟩
    refine ⟨readable_of_projection zeroRecord_le (f i) (fun X => ?_),
      readable_of_projection (info_le D) (f i) (fun X => ?_)⟩
    · obtain ⟨Z,hZ,hraw⟩ := test X
      have hface (n : ℕ) : AEStronglyMeasurable[Recovery.Plane.face] (bLp n i) ν.toMeasure :=
        (hBface n i).congr (hb n i).coeFn_toLp.symm
      rw [havg i X,havg i (Projection.operator _ zeroRecord_le X)]
      exact coupled_projection zeroRecord_le (fun _ => Recovery.Plane.face_le)
        r.field r.mesh hu X Z hZ hraw
        (r.forecast hν hS ha hl hn (Lp.memLp X) hZ hraw) (fun n => bLp n i) (b i) hface hw hN
    · obtain ⟨Z,hZ,hraw⟩ := test X
      have hext (n : ℕ) : AEStronglyMeasurable[information (L n)] (bLp n i) ν.toMeasure :=
        (hBext n i).congr (hb n i).coeFn_toLp.symm
      have hproj : Square ρ (fun n => ν.toMeasure[Z n | information (L n)] ∘ π n)
          (μ.toMeasure[⇑X | info D] ∘ G) :=
        ⟨((Lp.memLp X).condExp one_le_two).comp_measurePreserving r.field,
          fun n => ((hZ n).condExp one_le_two).comp_measurePreserving (r.mesh n),
          Recovery.Block.Unit.Moving.single hν hS ha hl hn
            (fun n => (r.mesh n).measurable) (fun n => (r.mesh n).map_eq)
            r.field.measurable r.field.map_eq r.limit hmove (Lp.memLp X) hZ hraw.limit⟩
      rw [havg i X,havg i (Projection.operator _ (info_le D) X)]
      exact coupled_projection (info_le D) (fun n => information_le (L n))
        r.field r.mesh hu X Z hZ hraw hproj (fun n => bLp n i) (b i) hext hw hN
  refine ⟨fun ω i => f i ω,hf,fun i => (hread i).1,?_,fun i => (hread i).2,?_⟩
  · intro i
    exact (((Recovery.Plane.markov hν hS ha hl hn).shared (f i) (Lp.memLp (f i))).mp
      (hread i).1).1
  · rw [variation_eq] at hcost
    exact (norm_rowDistance_eq (fun i => (hp i).coeFn_toLp) (fun _ => EventuallyEq.rfl)).symm.le.trans hcost

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
