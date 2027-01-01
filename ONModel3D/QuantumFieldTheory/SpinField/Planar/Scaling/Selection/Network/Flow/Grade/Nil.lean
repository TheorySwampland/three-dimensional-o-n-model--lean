module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Unary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Kernel

/-! Specialize the substitution rule at every finite order and test ideal membership with stationary arcs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Filter MvPowerSeries
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short
open scoped Topology

variable {σ ι J : Type} [Fintype ι] [DecidableEq ι] [CommRing J] [Algebra ℝ J]
    {t : MvPowerSeries σ ℝ} {f : (ι → ℝ) → ℝ} {g : ℝ → ℝ}

open Letter.Period.Separated (residue)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce reduce_eq)
open UniqueCFT.Rigidity.Arc (complexSeries scalar)

variable {Z : ι → MvPowerSeries ι ℝ} {p : MvPowerSeries ι ℝ} {M : ℕ}

theorem sample_unary (hz : ∀ i, constantCoeff (Z i) = 0)
    (φ : MvPowerSeries σ ℝ →ₐ[ℝ] Letter.Period.Separated.Quotient Z M)
    (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = constantCoeff t)
    (he : φ t = Germ.sample Z M f) (hg : AnalyticAt ℝ g (constantCoeff t)) :
    φ (Power.lift t g) = Germ.sample Z M (g ∘ f) := by
  have hA := φ.commutes (constantCoeff t)
  rw [← c_eq_algebraMap] at hA
  have hs : φ (t - C (constantCoeff t)) ∈
      RingHom.ker (residue (M := M) hz).toRingHom := by
    apply RingHom.mem_ker.mpr
    change residue (M := M) hz (φ _) = _
    rw [map_sub,map_sub,he,Germ.sample_zero _ _ hz,h₀,hA,AlgHom.commutes]
    exact sub_self _
  have hk := Ideal.pow_mem_pow hs (M+1)
  rw [Pole.nil Z M hz,Ideal.mem_bot,map_sub,hA] at hk
  exact unary (J := Letter.Period.Separated.Quotient Z M) (n := M+1) (t := t)
    φ (reduce Z M) hf h₀ he hk hg

theorem Realizes.of_sample (hf : AnalyticAt ℝ f 0)
    (he : ∀ M, reduce Z M p = Germ.sample Z M f) :
    Realizes Z p f := by
  refine ⟨hf,Extension.same_iff.mpr ?_⟩
  intro a ha n hn
  exact Selection.Linear.same_coeff (reduce_eq ha hn
    (show reduce Z n p = reduce Z n (Germ.formal f) from he n)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
