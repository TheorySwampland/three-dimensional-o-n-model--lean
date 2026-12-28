module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Shell

/-! A vanishing magnetic shear annihilates every third-order
directional contrast measured by a bounded radial functional. This
also holds in their pointwise closure, with no uniform norm bound on
the approximating functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open Insertion.Radial (Space)

variable {K : Kernel 2} {Δ h : ℝ}

/-- Only the magnetic radial space, with no putative stress label. -/
abbrev Magnetic (K : Kernel 2) (Δ : ℝ) := Space (magneticExtension K) Δ

def contrast (K : Kernel 2) (Δ : ℝ) (u v : Direction) (h : ℝ) : Magnetic K Δ :=
  (h ^ 3)⁻¹ • (shellState (magneticExtension K) Δ h u.val -
    shellState (magneticExtension K) Δ h v.val)

theorem contrast_sq (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hh : 0 < h) (h1 : h < 1) (u v : Direction) :
    ‖contrast K Δ u v h‖ ^ 2 = chordSquare K h u.val v.val / h ^ 6 := by
  have hw := (Inversion.realizable hc hh h1).2.2.2
  rw [contrast, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, ← pow_mul,
    ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    hw, hw, hw, hw, chordSquare]
  ring

theorem contrast_norm (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hh : 0 < h) (h1 : h < 1) {u v : Direction} (ho : u.val ⬝ᵥ v.val = 0) :
    ‖contrast K Δ u v h‖ ^ 2 = shearSquare (K 4) Δ h / chordScale Δ := by
  rw [contrast_sq hc hh h1, chord_square hc
    (fun l x _ => congrFun (magneticExtension_spin K 4 l) x) hh h1 u v ho,
    mul_div_cancel_left₀ _ (chordScale_pos Δ).ne']

theorem contrast_zero (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0))
    {u v : Direction} (ho : u.val ⬝ᵥ v.val = 0) :
    Tendsto (contrast K Δ u v) (𝓝[>] 0) (𝓝 0) := by
  have he := (hb.div_const (chordScale Δ)).sqrt
  rw [zero_div, Real.sqrt_zero] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply he.congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h hh
  rw [← contrast_norm hc hh.1 hh.2 ho, Real.sqrt_sq (norm_nonneg _)]

/-- A radial witness is tested only on differences. Its scalar
coefficient, which may diverge after dividing by the cube, cancels. -/
def Reads (K : Kernel 2) (Δ : ℝ) (F : Direction → ℝ) : Prop :=
  ∃ L : Magnetic K Δ →L[ℝ] ℝ, ∀ u v : Direction, u.val ⬝ᵥ v.val = 0 →
    Tendsto (fun h => L (contrast K Δ u v h)) (𝓝[>] 0) (𝓝 (F u - F v))

theorem closed_reads_eq (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0))
    {F : Direction → ℝ} (hF : F ∈ closure {f | Reads K Δ f})
    {u v : Direction} (ho : u.val ⬝ᵥ v.val = 0) : F u = F v := by
  refine closure_minimal (t := {f : Direction → ℝ | f u = f v}) ?_
    (isClosed_eq (continuous_apply u) (continuous_apply v)) hF
  rintro f ⟨L, hL⟩
  have hz := (L.continuous.tendsto 0).comp (contrast_zero hc hb ho)
  rw [map_zero] at hz
  exact sub_eq_zero.mp (tendsto_nhds_unique (hL u v ho) hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
