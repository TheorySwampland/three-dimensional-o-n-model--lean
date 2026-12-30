module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Zone

/-! Transfer the finite comparisons to an open plane algebra. The
ultraproduct retains the common spacings of both preparation vectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open Critical Filter
open Equator.Loop.Time.Light
open QFTInfra.Foundation (Point)
open Strong (zone sampled Local mesh_digits trimmed)
open Mesh (sample)
open Quantum (state)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer}
    {t : ℕ → ℝ} {a : ℕ → Spacing} {z : Collision.UnitFn}
    {Δ T R b α C ε : ℝ} {F G : Point 2 → ℝ} {D : Set ℂ}
    {x y : H} {v w : ℕ → H} {M : VonNeumannAlgebra H}

theorem plane (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Index) ≤ mesh U)
    (he : ∀ i, (a i).val = Real.exp (-t i))
    (h : ∀ m : ℕ, ∀ᶠ j in atTop, ∀ᶠ n in atTop, Comparison z (a j) Δ T R b α C ε m n)
    (hΔ : Δ < 3) (hCT : 0 ≤ C*T) (hd : ∀ z ∈ D, ‖z‖ ≤ R)
    (hF : Upper (3-Δ) (C*T) F) (hG : Upper (3-Δ) (C*T) G)
    (ha : Along D b (α*T) F G) (hm : Local J M (sampled (zone t D)))
    (hx : Tendsto v atTop (𝓝 x)) (hy : Tendsto w atTop (𝓝 y))
    (hf : ∀ m, Ultra.vector V (state (fun i => sample z (a i) (trimmed m F))) = J (v m))
    (hg : ∀ m, Ultra.vector V (state (fun i => sample z (a i) (trimmed m G))) = J (w m)) :
    Read.Align.Close M x y ε := by
  refine limit hx hy ?_
  filter_upwards [ha.trim hd] with m ha'
  have hh : ∀ᶠ p in V, Read.Align.Close (sampled (zone t D) p)
      ((state (fun i => sample z (a i) (trimmed m F))).val p)
      ((state (fun i => sample z (a i) (trimmed m G))).val p) (ε/2) := by
    apply Filter.Eventually.filter_mono hv
    rw [eventually_mesh]
    filter_upwards [(h m).filter_mono hu] with i hi
    filter_upwards [hi] with n hn
    filter_upwards [compare_zone hn (he i) hΔ hCT hd hF hG ha'] with k hk
    rw [Quantum.state_apply,Quantum.state_apply] at hk ⊢
    exact hk
  simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using
    transfer (mesh_digits hv) hm (hf m) (hg m) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
