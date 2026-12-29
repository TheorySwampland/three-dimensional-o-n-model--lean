module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Operator

/-! The plane amplitudes are unit sections. Inner products of all their
bounded translates are read on the same Hilbert ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave

open Filter Matrix
open scoped Topology

theorem norm_embed {A K : Type*} [Fintype A] [Fintype K] (w : Matrix A K ℝ)
    (h : (w * wᵀ).trace = 1) : ‖embed (w.map Complex.ofReal)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_embed, Lift.pairing, Matrix.trace_mul_comm]
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, RCLike.re_eq_complex_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Matrix.transpose_apply] using h

variable {ι : Type*} {A K : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (K i)]

def vacuum (W : ∀ i, Matrix (A i) (K i) ℝ) (h : ∀ i, (W i * (W i)ᵀ).trace = 1) :
    Ultra.sections (fun i => Space (A i) (K i)) :=
  ⟨fun i => embed ((W i).map Complex.ofReal), 1, fun i => (norm_embed _ (h i)).le⟩

theorem norm_vacuum (U : Ultrafilter ι) (W : ∀ i, Matrix (A i) (K i) ℝ)
    (h : ∀ i, (W i * (W i)ᵀ).trace = 1) : ‖Ultra.vector U (vacuum W h)‖ = 1 :=
  tendsto_nhds_unique (Ultra.norm_vector U (vacuum W h))
    (tendsto_const_nhds.congr fun i => (norm_embed _ (h i)).symm)

def Rep (U : Ultrafilter ι) (u : ∀ i, Matrix (A i) (K i) ℂ)
    (x : Ultra.Space U (fun i => Space (A i) (K i))) : Prop :=
  ∃ a : Ultra.sections (fun i => Space (A i) (K i)),
    (∀ i, a.val i = embed (u i)) ∧ Ultra.vector U a = x

theorem rep_vacuum (U : Ultrafilter ι) (W : ∀ i, Matrix (A i) (K i) ℝ)
    (h : ∀ i, (W i * (W i)ᵀ).trace = 1) :
    Rep U (fun i => (W i).map Complex.ofReal) (Ultra.vector U (vacuum W h)) :=
  ⟨vacuum W h, fun _ => rfl, rfl⟩

variable {U : Ultrafilter ι} {u v : ∀ i, Matrix (A i) (K i) ℂ}
    {x y : Ultra.Space U (fun i => Space (A i) (K i))}

theorem Rep.gram (hu : Rep U u x) (hv : Rep U v y) :
    Tendsto (fun i => Lift.pairing (u i) (v i)) U (𝓝 (inner ℂ x y)) := by
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  exact (Ultra.inner_vector U a b).congr fun i => by rw [ha, hb, inner_embed]

theorem Rep.act (hu : Rep U u x)
    (T : Ultra.operators (fun i => Space (A i) (K i)))
    (h : ∀ i, T.val i (embed (u i)) = embed (v i)) :
    Rep U v (Ultra.operator U T x) := by
  obtain ⟨a,ha,rfl⟩ := hu
  exact ⟨Ultra.act T a, fun i => by rw [Ultra.act_apply, ha, h], (Ultra.operator_vector U T a).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave
end
