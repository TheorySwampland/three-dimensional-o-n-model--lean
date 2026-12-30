module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Cross

/-! At one opening the field of a calibrated finite table may be
replaced by its cubic insertion, even against a moving exterior probe. -/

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

open Recovery.Strong.Magnetic (info info_mono)

def magnification (m n : ℕ) : Spacing :=
  ⟨(width m:ℝ)^n,pow_pos (Nat.cast_pos.mpr (width_pos m)) n⟩

theorem magnification_fits (hb : 1 < (width m:ℝ)) (R B : Spacing) :
    ∀ᶠ n in atTop, B.val ≤ (Dilation.mesh (magnification m n) R).val := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt hb
  filter_upwards [ht.eventually_ge_atTop (B.val / R.val)] with n hn
  exact (div_le_iff₀ R.property).mp hn

theorem chamber_remote (u : Radial.System Q Δ) {x y : Point 2} {R : Spacing}
    (hd : R.val + R.val ≤ QFTInfra.Foundation.radius (x-y))
    {Z : Radial.Ambient Q} (hZ : Z ∈ Radial.interior Q y R) : Z ∈ Radial.exterior u x R := by
  have hc : chamber y R ⊆ remote x R := @Current.Lattice.Unique.disk_clear x y R R hd
  exact (remote_mem u x R _).mpr (((chamber_mem u y R _).mp hZ).mono (info_mono hc))

namespace CubicTest

variable {z : space Q Δ} (u : CubicTest v T z) (h : Vertex.Joint Q)

private theorem out_norm (x : Point 2) (R : Spacing)
    (Y : Radial.Ambient Q) (hY : Y ∈ Radial.exterior v.system x R) :
    ‖Radial.outward v.system x R ⟨Y,hY⟩‖ ≤ ‖Y‖ :=
  Radial.outward_norm v.system x R ⟨Y,hY⟩

private theorem in_norm (x : Point 2) (R : Spacing) (hR : (Model.ball u.n).val ≤ R.val)
    (Y : Radial.Ambient Q) (hY : Y ∈ Radial.exterior v.system x R) :
    ⟪(u.field x).val,Y⟫ =
      ⟪flow G Δ ((Model.ball u.n).val/R.val) ((v.cylinder u.f).read v.system),
        Radial.outward v.system x R ⟨Y,hY⟩⟫ := by
  let t : Spacing := ⟨(Model.ball u.n).val/R.val,div_pos (Model.ball u.n).property R.property⟩
  have ht : t.val ≤ 1 := (div_le_one R.property).mpr hR
  have he := Radial.crossed v.system x (t := t) (r := Model.ball u.n) (R := R)
      (mul_div_cancel₀ _ R.property.ne').symm ht (u.field x) ⟨Y,hY⟩
  rw [u.field_read] at he
  exact he

private theorem insert_norm (x : Point 2) (R : Spacing)
    (Y : Radial.Ambient Q) (hY : Y ∈ Radial.exterior v.system x R) :
    ⟪Vertex.insertion v.system h z x R,Y⟫ = ⟪(R.val^3)⁻¹ • z,Radial.outward v.system x R ⟨Y,hY⟩⟫ := by
  rw [Vertex.insertion,real_inner_smul_left,real_inner_smul_left]
  exact congrArg ((R.val^3)⁻¹ * ·) (Vertex.chart_outer v.system x R h z ⟨Y,hY⟩)

private theorem sub_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) (C D : ℝ) (h : ‖x-y‖ ≤ C) (h' : ‖z‖ ≤ D) :
    |⟪x,z⟫ - ⟪y,z⟫| ≤ C*D := by
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm _ z).trans
    (mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h))

theorem compare (hz : Eigen G Δ 3 z) (hT : 0 ≤ T) (x : Point 2) (R : Spacing) (hR : (Model.ball u.n).val ≤ R.val)
    (Y : Radial.Ambient Q) (hY : Y ∈ Radial.exterior v.system x R) :
    |⟪(u.field x).val,Y⟫ - ⟪Vertex.insertion v.system h z x R,Y⟫| ≤
      ((Model.ball u.n).val/R.val)^T *
        ‖(v.cylinder u.f).read v.system - ((Model.ball u.n).val^3)⁻¹ • z‖ * ‖Y‖ := by
  rw [in_norm u x R hR Y hY,insert_norm (v := v) (z := z) h x R Y hY]
  have hstep := u.transport hz hT R hR
  dsimp only at hstep
  refine sub_pair (E := space Q Δ) (flow G Δ ((Model.ball u.n).val/R.val)
    ((v.cylinder u.f).read v.system)) ((R.val^3)⁻¹ • z)
      (Radial.outward v.system x R ⟨Y,hY⟩) _ ‖Y‖ ?_ (out_norm (v := v) x R Y hY)
  exact hstep

theorem probe_limit (hz : Eigen G Δ 3 z) {k : ℕ} (hT : (k:ℝ) < T) (x : ℕ → Point 2) (R : Spacing)
    (Y : ℕ → Radial.Ambient Q) {C : ℝ} (hC : ∀ n, ‖Y n‖ ≤ C)
    (hY : ∀ᶠ n in atTop, Y n ∈ Radial.exterior v.system (x n) (Dilation.mesh (magnification m n) R)) :
    Tendsto (fun n => (b^n)^k * (⟪(u.field (x n)).val,Y n⟫ -
      ⟪Vertex.insertion v.system h z (x n) (Dilation.mesh (magnification m n) R),Y n⟫))
        atTop (𝓝 0) := by
  let B := Model.ball u.n
  let H := ‖(v.cylinder u.f).read v.system - (B.val^3)⁻¹ • z‖
  have hb : 1 < b := one_lt_two.trans v.wide
  have ht := (weighted_decay hb hT 0).mul_const ((B.val/R.val)^T * H * C)
  rw [zero_mul] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [hY,magnification_fits hb R B] with n h₁ h₂
  let D := Dilation.mesh (magnification m n) R
  have h₃ := u.compare h hz ((Nat.cast_nonneg k).trans hT.le) (x n) D h₂ (Y n) h₁
  have he : (B.val/D.val)^T = (B.val/R.val)^T * (b^(-T))^n := by
    have hp : 0 < b := zero_lt_one.trans hb
    have he' : B.val/D.val = (B.val/R.val)*(b^n)⁻¹ := by
      change B.val / (b^n * R.val) = _
      rw [mul_comm,← div_div,div_eq_mul_inv]
    rw [he',Real.mul_rpow (div_nonneg B.property.le R.property.le) (by positivity),
      Real.inv_rpow (by positivity),Real.rpow_neg hp.le,inv_pow,← Real.rpow_natCast_mul hp.le,
      mul_comm (n:ℝ),Real.rpow_mul_natCast hp.le]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b^n)^k)]
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (b^n)^k)).trans ?_
  change (b^n)^k * ((B.val/D.val)^T * H * ‖Y n‖) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC n)
    (mul_nonneg (Real.rpow_nonneg (div_nonneg B.property.le D.property.le) _) (norm_nonneg _)))
      (by positivity : 0 ≤ (b^n)^k)).trans_eq ?_
  rw [he,Band.Path.pathRate,pow_zero]
  ring

end CubicTest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
