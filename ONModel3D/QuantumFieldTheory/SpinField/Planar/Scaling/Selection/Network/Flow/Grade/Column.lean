module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Covariant

/-! Spread a fixed coordinate using the sector of the chosen cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Band

open Eliminate (low bandTurn)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Critical Matrix
open scoped RealInnerProductSpace Classical

variable {κ ι J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ] [Fintype ι]
    {Q : FieldLaw 2} {Δ p₀ : ℝ} {s : Spectrum Q Δ}
    {e : OrthonormalBasis κ ℝ (low Q Δ p₀)}
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal p₀))
    {x : κ → Space J}

theorem expand_turn (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    (g : Group3) (v : low Q Δ p₀) (j : κ) :
    ∑ i, ⟪e i,v⟫ * ⟪e j,bandTurn s.system s.orthogonal g (e i)⟫ =
      ⟪e j,bandTurn s.system s.orthogonal g v⟫ := by
  conv_rhs => rw [← e.sum_repr' v,map_sum,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact (real_inner_smul_right (e j) (bandTurn s.system s.orthogonal g (e i)) ⟪e i,v⟫).symm

theorem Covariant.expand (hx : Covariant s e x) (g : Group3) (v : low Q Δ p₀) :
    action J g (∑ i, algebraMap ℝ J ⟪e i,v⟫ • x i) =
      ∑ j, algebraMap ℝ J ⟪e j,bandTurn s.system s.orthogonal g v⟫ • x j := by
  rw [map_sum]
  simp only [map_smul,hx g,Finset.smul_sum,smul_smul,← map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_smul,← map_sum,expand_turn s e g v j]

theorem spread_entry (e : OrthonormalBasis κ ℝ (low Q Δ p₀)) (i : κ) (j : ι) :
    Flow.entry i j (Grade.Fixed.spread s e u) =
      ⟪e i, Grade.Fixed.includeBand s (u j)⟫ := by
  change Coordinate.chart e (Grade.Fixed.includeBand s ((Coordinate.chart u).symm (Pi.single j 1))) i = _
  rw [Coordinate.single,Coordinate.component]

theorem Covariant.column (hx : Covariant s e x) (g : Group3) (v : ι → J) :
    action J g (fill x (coeff J (Grade.Fixed.spread s e u) *ᵥ v)) =
      fill x (coeff J (Grade.Fixed.spread s e u) *ᵥ v) := by
  rw [fill_coeff,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : bandTurn s.system s.orthogonal g (Grade.Fixed.includeBand s (u i)) =
      Grade.Fixed.includeBand s (u i) := Subtype.ext ((u i).property.2 g)
  simp only [map_smul,spread_entry,hx.expand g,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Band
end
