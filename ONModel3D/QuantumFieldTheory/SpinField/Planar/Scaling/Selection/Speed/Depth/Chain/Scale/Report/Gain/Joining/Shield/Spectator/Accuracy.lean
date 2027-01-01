module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A fixed finite drawing is eventually resolved to arbitrary relative accuracy on every ambient mesh sequence tending to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Geometry
open QFTInfra.Foundation (Point Config radius)
open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Network.Diagram (Shape Data Leg Branch Chain size first)
open Equator.Rigid (axialUnit normalizedKernel Growth)
open Cut (Atom label)
open scoped Topology Classical
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {s : Shape} {x : Data s} {B : ℕ} {A Δ ε : ℝ} {R τ : Spacing} {t : ℕ → ℝ}

theorem resolution_at (ha : Vanishing (fun j => spacing (t j)))
    (hf : ∀ᶠ j in atTop, Tree.Fits R (t j) A B x) {u : Atom s} (hu : Allowed u)
    (hε : 0 < ε) : ∀ᶠ j in atTop, Accurate R (t j) ε B x u := by
  have hB : (0:ℝ) < B := Nat.cast_pos.mpr hf.exists.choose_spec.pos
  have hi : ∀ᶠ j in atTop, Fine R (t j) ε B x := by
    unfold Fine
    exact eventually_all.mpr fun i => ha.eventually_le_const
      (mul_pos hε (mul_pos R.property (Diagram.positive hB x (first i))))
  filter_upwards [hi,hf] with j hj h
  exact hj.accurate h hε.le u hu

theorem approach (ha : Vanishing (fun j => spacing (t j)))
    (hf : ∀ᶠ j in atTop, Tree.Fits R (t j) A B x) {u : Atom s} (hu : Allowed u) :
    Tendsto (fun j => Stress.position (spacing (t j)) (site R (t j) B x u)) atTop
      (𝓝 (loc B x u)) ∧
    Tendsto (fun j => width R (t j) B x u) atTop (𝓝 (unit B x u)) := by
  have hp := unit_pos (Nat.cast_pos.mpr hf.exists.choose_spec.pos) x u
  constructor
  · refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [resolution_at ha hf hu (div_pos hδ (mul_pos (by norm_num : (0:ℝ) < 16) hp))]
      with j hj
    rw [dist_eq_norm]
    refine ((Collision.norm_le_radius _).trans hj.point).trans_lt ?_
    field_simp
    linarith
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [resolution_at ha hf hu (div_pos (half_pos hδ) hp)] with j hj
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hj.upper)]
  exact hj.error.trans_lt ((div_mul_cancel₀ _ hp.ne').trans_lt (half_lt_self hδ))

theorem mesh_limit (ha : Vanishing (fun j => spacing (t j)))
    (hf : ∀ᶠ j in atTop, Tree.Fits R (t j) A B x) (hB : (0:ℝ) < B) (τ : Spacing)
    {u : Atom s} (hu : Allowed u) :
    Tendsto (fun j => (spacing (t j)).val / (Short.mesh R τ (t j) B x u).val)
      atTop (𝓝 (label τ B hB x u).2.1.val) := by
  have h := (approach ha hf hu).2
  rcases u with i | ⟨i,j,p,k⟩
  · exact h
  refine (h.mul_const τ.val).congr fun n => ?_
  change (spacing (t n)).val / (Cut.Lattice.atMark R (t n) B x i j).val * τ.val =
    (spacing (t n)).val / (τ.val⁻¹ * (Cut.Lattice.atMark R (t n) B x i j).val)
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv,inv_inv]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
