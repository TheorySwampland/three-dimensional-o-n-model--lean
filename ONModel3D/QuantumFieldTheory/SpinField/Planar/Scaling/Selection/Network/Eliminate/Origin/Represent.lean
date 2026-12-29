module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Riesz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Operator

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin

open Filter MeasureTheory Critical QFTInfra.Foundation
open Recovery.Strong.Magnetic (info info_le)
open Stress.Fixed (Observable IsBoundedObservable)
open Letter.Packet.Field.Plane.Projection (operator bound range symmetric)
open Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart (riesz)
open scoped Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {μ : FieldLaw 2}
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {N : ℕ → ℕ}
    {ν : ProbabilityMeasure Ω} {X : ℕ → Observable} {B : ℝ}
    {I : Set (Point 2)} {U : Ultrafilter ℕ}

def response (ν : ProbabilityMeasure Ω) (X : ℕ → Observable)
    (Y : Reading ρ μ π G N) (n : ℕ) : ℝ :=
  ∫ σ, X n σ * Y.value n σ ∂ν.toMeasure

/-- A signed middle-wall estimate only tests genuine exterior lattice
readings with a common bound for the chosen sequence. -/
def Estimate (ν : ProbabilityMeasure Ω) (X : ℕ → Observable) (ρ : Measure Ξ)
    (μ : FieldLaw 2) (π : ℕ → Ξ → Ω) (G : Ξ → Field 2) (N : ℕ → ℕ)
    (I : Set (Point 2)) (B : ℝ) : Prop :=
  ∀ (Y : Reading ρ μ π G N) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
    |response ν X Y n| ≤ B * ‖operator μ.toMeasure (info_le I) Y.magnetic‖ + ε

private theorem along {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ i in U, |f i| ≤ C + ε) :
    Tendsto f (U : Filter ℕ) (𝓝 (limUnder (U : Filter ℕ) f)) ∧
    |limUnder (U : Filter ℕ) f| ≤ C := by
  have hm : Set.Icc (-(C+1)) (C+1) ∈ U.map f :=
    Ultrafilter.mem_map.mpr ((h 1 one_pos).mono fun i hi => abs_le.mp hi)
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  have ht : Tendsto f (U : Filter ℕ) (𝓝 (limUnder (U : Filter ℕ) f)) :=
    tendsto_nhds_limUnder ⟨a,ha⟩
  exact ⟨ht,le_of_forall_pos_le_add fun ε hε => le_of_tendsto ht.abs (h ε hε)⟩

/-- One vector represents every coupled exterior test along the chosen
ultrafilter. It is measurable in the interior magnetic record. -/
theorem represent
    (hg : MeasurePreserving G ρ μ.toMeasure)
    (hX : ∀ n, IsBoundedObservable (X n)) (hB : 0 ≤ B)
    (hU : (U : Filter ℕ) ≤ atTop) (h : Estimate ν X ρ μ π G N I B) :
    ∃ w : Lp ℝ 2 μ.toMeasure, ‖w‖ ≤ B ∧ AEStronglyMeasurable[info I] w μ.toMeasure ∧
      ∀ Y : Reading ρ μ π G N,
        Tendsto (response ν X Y) (U : Filter ℕ) (𝓝 ⟪w,Y.magnetic⟫) := by
  let P := operator μ.toMeasure (info_le I)
  let m (Y : Reading ρ μ π G N) := limUnder (U : Filter ℕ) (response ν X Y)
  have hs (Y : Reading ρ μ π G N) :
      Tendsto (response ν X Y) (U : Filter ℕ) (𝓝 (m Y)) ∧
        |m Y| ≤ B * ‖P Y.magnetic‖ :=
    along fun ε hε => (h Y ε hε).filter_mono hU
  have harray (n : ℕ) (a : Fin n → ℝ) (y : Fin n → Reading ρ μ π G N) :
      (∑ i, a i * m (y i))^2 ≤ B^2 * ‖∑ i, a i • P (y i).magnetic‖^2 := by
    let Z := Reading.combine hg a y
    have ht : Tendsto (response ν X Z) (U : Filter ℕ) (𝓝 (∑ i, a i * m (y i))) := by
      refine (tendsto_finsetSum Finset.univ fun i _ =>
        ((hs (y i)).1.const_mul (a i))).congr fun k => ?_
      exact (Reading.combine_pair hg a y ν (hX k) k).symm
    have he : P Z.magnetic = ∑ i, a i • P (y i).magnetic := by
      change P (∑ i, a i • (y i).magnetic) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul P _ _
    rw [tendsto_nhds_unique ht (hs Z).1,← he,← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hs Z).2 2
  obtain ⟨v,hv,he⟩ := riesz (fun Y : Reading ρ μ π G N => P Y.magnetic) m
    (sq_nonneg B) harray
  refine ⟨P v,(bound (info_le I) v).trans ((sq_le_sq₀ (norm_nonneg _) hB).mp hv),
    range (info_le I) v,fun Y => ?_⟩
  rw [show ⟪P v,Y.magnetic⟫ = ⟪v,P Y.magnetic⟫ from symmetric (info_le I) v Y.magnetic,he Y]
  exact (hs Y).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin
end
