module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Region

/-! The common field translation moves a magnetic window by its whole
closed support. The regional statement follows by linearity and closure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical MeasureTheory QFTInfra.Foundation Stress
open Selection.Letter.Packet.Field.Radial
open Equator.Rigid (normalizedLaw)
open Stress.Shear.Net.Window (raw)
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within regionSpace)
open Selection.Letter.Packet.Field.Annulus (move_preserving move)

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ)

def shift (u : Point 2) : Ambient Q →ₗᵢ[ℝ] Ambient Q :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (move_preserving s.normalized u)

theorem shift_raw (u : Point 2) (a : Block) :
    shift s u (raw s.regular.products a) =
      raw s.regular.products (a.map (SchwartzMap.compSubConstCLM ℝ u)) := by
  have hp := move_preserving s.normalized u
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (raw s.regular.products a) hp,
    hp.quasiMeasurePreserving.ae (Shear.Net.Law.product_ae s.regular.products a.tests),
    Shear.Net.Law.product_ae s.regular.products
      (a.map (SchwartzMap.compSubConstCLM ℝ u)).tests] with ω h₁ h₂ h₃
  refine h₁.trans (h₂.trans (Eq.trans ?_ h₃.symm))
  refine Finset.prod_congr rfl fun k _ => congrArg ω (SchwartzMap.ext fun y => ?_)
  rfl

theorem shift_within (u : Point 2) {V : Set (Point 2)} {a : Block} (h : Within V a) :
    Within ((· - u) ⁻¹' V) (a.map (SchwartzMap.compSubConstCLM ℝ u)) :=
  fun k => ⟨(h k).1.comp_homeomorph (Homeomorph.subRight u),fun _ hy =>
    (h k).2 (tsupport_comp_subset_preimage ⇑(a.f k)
      (continuous_id.sub (continuous_const (y := u))) hy)⟩

theorem shift_region (u : Point 2) {V : Set (Point 2)} {F : Ambient Q}
    (h : F ∈ regionSpace s.regular.products V) :
    shift s u F ∈ regionSpace s.regular.products ((· - u) ⁻¹' V) := by
  refine map_mem_closure (shift s u).continuous h fun G hG => ?_
  have hle : (Submodule.span ℝ {P | ∃ a : Block, Within V a ∧ P = raw s.regular.products a}).map
      (shift s u).toLinearMap ≤
      Submodule.span ℝ {P | ∃ a : Block, Within ((· - u) ⁻¹' V) a ∧ P = raw s.regular.products a} := by
    rw [Submodule.map_span_le]
    rintro P ⟨a,ha,rfl⟩
    exact Submodule.subset_span ⟨_,shift_within u ha,shift_raw s u a⟩
  exact hle ⟨G,hG,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
