module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log

/-! At all sufficiently large common depths the translated
mixed list is available on its own observation scale. The power of
the period bounding the translation is independent of that scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network TreeJet Reference Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Contact (marks)
open Reconcile.Transport (Position)
open Meet (PositiveScale depth window lower_depth)
open QFTInfra.Foundation (Point radius)
open Real (log exp)
open scoped Classical Topology

variable {κ A : Type} [Fintype κ] [Fintype A] {F : Flow.Frame κ} {m g : ℕ}
    {K : Channel (width m) A} {ε B : ℝ} {ρ : Spacing} {w : ℕ → ℝ} {l : Filter ℕ}

theorem available (b : Book κ) (hm : F.period = (width m:ℝ)) (hA : 1 ≤ F.protect)
    (hc : Meet.Mixing.Interior K) (hb : b.unit.val ≤ 1)
    (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε) (hρ : 2*ρ.val ≤ ε) (hr : ρ.val ≤ 1)
    (hw : PositiveScale l w) (hB : 0 ≤ B) :
    ∃ C ≥ (1:ℝ), ∀ᶠ D : ℕ in atTop, ∀ᶠ s in l,
      let j := depth w D s
      ∀ (t : F.Tone), F.size t ≤ B*window w s →
      ∀ (i : ℤ), |(i:ℝ)| ≤ B*window w s → ∀ j' : ℕ, (j':ℤ) = j+i →
      ∀ u, Ready ε t j' u → Ready ε t (j'-1) u ∧ (u.card:ℝ) ≤ C*window w s ∧
      ∀ z₀ z' : Point 2, radius (z' + F.period^i • Limb.origin t - z₀) ≤ exp (B*window w s) →
        ‖displacement t (z₀-z') j i‖ ≤ F.period^(3*j/2) / 8 ∧
        ∀ z r n, Position K g j' ρ (marks b t j' u) (translated b t z (z₀-z') r n j i u) := by
  obtain ⟨C,hC,h₁⟩ := entry_at b hm hA hc hb hg hε hρ hr
  refine ⟨max 1 (C*B),le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop ⌈C*(1+B)+B+1⌉₊,
    eventually_ge_atTop ⌈2*((B+log 24)/log F.period + 1)⌉₊] with D hd hd'
  filter_upwards [hw.large] with s hs j t ht i hi j' hj u hu
  have h₂ := depth_room hB hC hs (Nat.ceil_le.mp hd) (lower_depth w D s) hj hi ht
  obtain ⟨hp,hq,hv⟩ := h₁ t j' h₂.1 u hu
  refine ⟨hp,hq.trans ?_,fun z₀ z' hz => ⟨travel hB hs (Nat.ceil_le.mp hd')
    (lower_depth w D s) hz,fun z r n => hv _ (word b z (z₀-z') r n hj hu)⟩⟩
  exact (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hC)).trans
    ((mul_assoc C B _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (zero_le_one.trans hs)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
