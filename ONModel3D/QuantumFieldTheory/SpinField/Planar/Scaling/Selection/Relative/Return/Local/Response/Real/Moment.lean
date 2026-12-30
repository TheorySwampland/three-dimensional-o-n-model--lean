module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Moment

/-! A mixture of finitely many translated tables and cubic insertions
has bounded moments uniformly as the configuration expands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference MeasureTheory Filter Stress Finset
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Insertion.Radial (Eigen flow UnitRadius)
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "G" => magneticExtension (normalizedKernel Q)
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "b" => (width m:ℝ)

/-- Uniform integer moments of a sequence of field observations. -/
def UniformMoment (Q : FieldLaw 2) (F : ℕ → Field 2 → ℝ) : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∃ C : ℝ, ∀ n, MemLp (F n) p (normalizedLaw Q).toMeasure ∧ lpNorm (F n) p (normalizedLaw Q).toMeasure ≤ C

namespace UniformMoment

variable {F H : ℕ → Field 2 → ℝ}

theorem mul (hF : UniformMoment Q F) (hH : UniformMoment Q H) :
    UniformMoment Q (fun n ω => F n ω * H n ω) := by
  intro p hp
  have := LocalTest.doubled p
  obtain ⟨C,hC⟩ := hF (2*p) (by omega)
  obtain ⟨D,hD⟩ := hH (2*p) (by omega)
  refine ⟨C*D,fun n => ⟨(hC n).1.mul (hD n).1,?_⟩⟩
  have hh : eLpNorm (fun ω => F n ω * H n ω) p μ ≤
      eLpNorm (F n) (↑(2*p:ℕ)) μ * eLpNorm (H n) (↑(2*p:ℕ)) μ :=
    eLpNorm_smul_le_mul_eLpNorm (hC n).1.aestronglyMeasurable (hD n).1.aestronglyMeasurable
  refine le_trans ?_ (mul_le_mul (hC n).2 (hD n).2 lpNorm_nonneg (lpNorm_nonneg.trans (hC n).2))
  rw [← toReal_eLpNorm,← toReal_eLpNorm,← toReal_eLpNorm,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (hC n).1.eLpNorm_ne_top (hD n).1.eLpNorm_ne_top) hh

theorem product {ι : Type*} (J : Finset ι) (f : ι → ℕ → Field 2 → ℝ)
    (hf : ∀ i ∈ J, UniformMoment Q (f i)) :
    UniformMoment Q (fun n ω => ∏ i ∈ J, f i n ω) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact fun p _ => ⟨lpNorm (fun _ : Field 2 => (1:ℝ)) p μ,fun _ => ⟨memLp_const _,le_rfl⟩⟩
  | @insert i J hi ih =>
    simp only [prod_insert hi]
    exact (hf i (mem_insert_self ..)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem ambient (hF : UniformMoment Q F) :
    ∃ C : ℝ, ∃ Y : ℕ → Radial.Ambient Q, ∀ n, ⇑(Y n) =ᵐ[μ] F n ∧ ‖Y n‖ ≤ C := by
  obtain ⟨C,hC⟩ := hF 2 le_rfl
  rw [Nat.cast_ofNat] at hC
  refine ⟨C,fun n => (hC n).1.toLp (F n),fun n => ⟨(hC n).1.coeFn_toLp,?_⟩⟩
  rw [Lp.norm_toLp,toReal_eLpNorm]
  exact (hC n).2

end UniformMoment

theorem CubicTest.uniform {z : space Q Δ} (u : CubicTest v T z) (x : ℕ → Point 2) :
    UniformMoment Q (fun n => ⇑(u.field (x n)).val) := by
  intro p _
  let f := mean v.W u.n u.f
  have hf : MemLp f p μ := (v.cylinder u.f).mem (normalizedLaw Q) p
  refine ⟨lpNorm f p μ,fun n => ?_⟩
  have hm := Annulus.move_preserving v.system.normalized (x n)
  refine ⟨(hf.comp_measurePreserving hm).ae_eq (u.field_repr _).symm,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (u.field_repr (x n)),
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hm,toReal_eLpNorm]

theorem uniform_insertion (u : Radial.System Q Δ) (h : Vertex.Joint Q)
    {z : space Q Δ} (hz : Eigen G Δ 3 z) (x : ℕ → Point 2) {R : Spacing} {r : ℕ → Spacing}
    (hr : ∀ n, R.val ≤ (r n).val) :
    UniformMoment Q (fun n => ⇑(Vertex.insertion u h z (x n) (r n))) := by
  intro p hp
  refine ⟨(R.val^3)⁻¹ * lpNorm (Vertex.realize u h z) p μ,
    fun n => ⟨Vertex.insertion_moment u h hz hp _ _,?_⟩⟩
  rw [Vertex.insertion_cost]
  exact mul_le_mul_of_nonneg_right (inv_anti₀
    (pow_pos R.property 3) (pow_le_pow_left₀ R.property.le (hr n) 3)) lpNorm_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
