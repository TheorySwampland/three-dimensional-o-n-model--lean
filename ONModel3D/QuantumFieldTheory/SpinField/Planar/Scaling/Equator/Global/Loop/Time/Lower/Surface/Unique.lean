module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Cluster

/-! Spatially invariant vectors are multiples of the cyclic vacuum on an irreducible generated plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Set
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane time position develop plane_develop isOpen_develop)
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (Apart)
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open UniqueCFT.Modular.Table (translation)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {T : Translation H}
    {U V : Set Point} {A B : VonNeumannAlgebra H}
open Filter Metric
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open scoped Topology

variable {Ω x : H} {L : ℝ} {l : Ultrafilter ℕ}

theorem fixed_unique (hM : Generated M) (hT : Spatial T M)
    (ha : ∀ {D E : Set ℂ}, IsOpen D → Disjoint E D → Apart (M E) (M D))
    (hi : ∀ a ∈ (M univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hc : Cyclic (M (ball 0 1)) Ω)
    (hΩ : ‖Ω‖ = 1) (hv : ∀ p, T.op p Ω = Ω) (hx : ∀ y, T.op (plane y) x = x) :
    x = inner ℂ Ω x • Ω := by
  let y := x - inner ℂ Ω x • Ω
  have hy : ∀ z, T.op (plane z) y = y := by
    intro z
    unfold y
    rw [map_sub,map_smul,hx,hv]
  have ho : inner ℂ y Ω = 0 := by
    have he : inner ℂ Ω y = 0 := by
      unfold y
      rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hΩ]
      simp
    rw [← inner_conj_symm,he,map_zero]
  have hn : ∀ z : H, inner ℂ y z = 0 := by
    intro z
    have he : (fun w : H => inner ℂ y w) = fun _ => (0:ℂ) :=
      DenseRange.equalizer hc (continuous_const.inner continuous_id) continuous_const
        (funext fun X => fixed_inner (Ultrafilter.of_le atTop) hM hT ha hi hv hy ho X.property)
    exact congrFun he z
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (hn y))

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
