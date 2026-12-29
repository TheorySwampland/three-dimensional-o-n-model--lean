module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Pair

/-! The normalizing gain is positive. Incorporate it in the
lattice unit on the given subsequence before applying magnetic
separation and plane reflection positivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Filter
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open MeasureTheory NonGaussian
open scoped Topology

variable {Q : FieldLaw 2} {Δ : ℝ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem source (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    (∃ (a : ℕ → Spacing) (z : Spacing → Spacing), Vanishing a ∧
      Tendsto (fun i => law ν S z (a i)) atTop (𝓝 (normalizedLaw Q))) ∧
    (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2) := by
  constructor
  · obtain ⟨a,ha,hl⟩ := hQ
    let z := probeUnit ν S p
    let w := fun b => (⟨gain Q * (z b).val,mul_pos s.positive (z b).property⟩ : Spacing)
    refine ⟨a,w,ha,(tendsto_map_smul hl (tendsto_const_nhds (x := gain Q))).congr fun i => ?_⟩
    rw [law_change ν hS z w (a i)]
    simp only [w,mul_div_cancel_right₀ _ (z (a i)).property.ne']
    rfl
  intro h
  have he := second_map_smul Q (gain Q) (componentTest 0 p)
  change (Q.map (fun ω => gain Q • ω)).toMeasure = _ at h
  rw [(cluster_unit hν hS hp hQ).2,mul_one,h,integral_dirac] at he
  exact (sq_pos_of_pos s.positive).ne (by simpa using he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
