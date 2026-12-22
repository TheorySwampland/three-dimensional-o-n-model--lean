module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Continuity

/-! The normal translations form a positive strongly continuous contraction semigroup on the space of point words. Use the same normal displacements as the critical field construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half

open Filter MeasureTheory QFTInfra.Foundation Spatial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
   coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal)
open Critical.Rotation (MirrorState localSide)
open Critical.Vacuum (Gram gramForm)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}

variable {P : Frame} [f.NeBot] (h : Limit.Joint ν η f v)
open Critical.Rotation (half normal)
open scoped NNReal
abbrev Direction (P : Frame) := Critical.Reconstruction.Normal P.mirror.reflect (half P.mirror)

theorem translate_zero_eq : translate h (0 : Offset P) = 1 :=
  ContinuousLinearMap.ext (translate_zero h)

theorem translate_mul (a b : Offset P) : translate h a * translate h b = translate h (a+b) :=
  ContinuousLinearMap.ext (fun x => (translate_add h a b x).symm)

theorem translate_commute (a b : Offset P) : Commute (translate h a) (translate h b) := by
  show translate h a * translate h b = translate h b * translate h a
  rw [translate_mul,translate_mul,add_comm]

theorem translate_star (a : Offset P) : star (translate h a) = translate h (adj a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,translate_adjoint]

def time (n : Direction P) (t : ℝ) (ht : 0 ≤ t) : (gram h P).Space →L[ℂ] (gram h P).Space :=
  translate (P := P) h (n.displacement t ht)

theorem time_zero (n : Direction P) : time h n 0 le_rfl = 1 := by
  have he : n.displacement 0 le_rfl = 0 := Subtype.ext (zero_smul _ n.vector)
  rw [time,he,translate_zero_eq]

theorem time_add (n : Direction P) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    time h n (s+t) (add_nonneg hs ht) = time h n s hs * time h n t ht := by
  unfold time
  rw [translate_mul]
  exact congrArg (translate h) (Subtype.ext (add_smul s t n.vector))

theorem time_selfAdjoint (n : Direction P) (t : ℝ) (ht : 0 ≤ t) :
    IsSelfAdjoint (time h n t ht) := by
  show star (translate (P := P) h (n.displacement t ht)) = translate (P := P) h (n.displacement t ht)
  rw [translate_star]
  apply congrArg (translate h)
  apply Subtype.ext
  change -P.mirror.reflect (t • n.vector) = t • n.vector
  rw [map_smul,n.reflected,smul_neg,neg_neg]

theorem time_nonneg (n : Direction P) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ time h n t ht := by
  have ht' : 0 ≤ t/2 := by positivity
  have hx := (time_selfAdjoint h n (t/2) ht').mul_self_nonneg
  rw [← time_add] at hx
  simpa only [add_halves] using hx

theorem time_norm_le (n : Direction P) (t : ℝ) (ht : 0 ≤ t) : ‖time h n t ht‖ ≤ 1 :=
  translate_norm_le h _

theorem continuous_time (n : Direction P) (x : (gram h P).Space) :
    Continuous (fun t : Set.Ici (0 : ℝ) => time h n t.val t.property x) := by
  simpa only [Function.comp_def,time] using (continuous_translate h x).comp n.continuous_displacement

theorem continuous_time_pos (n : Direction P) (x : (gram h P).Space) :
    Continuous (fun t : Set.Ioi (0 : ℝ) => time h n t.val (le_of_lt t.property) x) := by
  have hc : Continuous (fun t : Set.Ioi (0 : ℝ) =>
      (⟨t.val,le_of_lt t.property⟩ : Set.Ici (0 : ℝ))) :=
    continuous_subtypeVal.subtype_mk _
  simpa only [Function.comp_def] using (continuous_time h n x).comp hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
