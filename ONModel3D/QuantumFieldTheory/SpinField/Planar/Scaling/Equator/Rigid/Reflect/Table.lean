module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Residual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Similarity

/-! An inversion test requiring two point evaluations per configuration.
Only higher even words occur and each has its own open region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open ConformalFieldTheory
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions)
open UniqueCFT.Tube (ordered_nonempty ordered_injective ordered_open)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {n : ℕ} {Δ : ℝ} {l : Fin n → Fin 2}
    {A : ℕ → Kernel 2} {d : ℕ → ℝ} {K : Kernel 2} {u : ℕ → ℕ}

/-- At each radius use the same measured exponent on both sides. -/
def Matches (A : ℕ → Kernel 2) (d : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2,
    ∃ x : Config 2 n, Function.Injective x ∧ Away x ∧
      ∀ᶠ y in 𝓝 x, Tendsto
        (fun m => A m n l (positions y) - FirstZero.Ball.weight (d m) y * A m n l y)
        atTop (𝓝 0)

def Along (A : ℕ → Kernel 2) (d : ℕ → ℝ) (u : ℕ → ℕ) (K : Kernel 2) (Δ : ℝ) : Prop :=
  Tendsto (d ∘ u) atTop (𝓝 Δ) ∧
    ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      Tendsto (fun j => A (u j) n l x) atTop (𝓝 (K n l x))

theorem Along.limit (ha : Along A d u K Δ)
    (l : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x) (hz : Away x) :
    Tendsto (fun j => A (u j) n l (positions x) -
      FirstZero.Ball.weight (d (u j)) x * A (u j) n l x)
      atTop (𝓝 (K n l (positions x) - FirstZero.Ball.weight Δ x * K n l x)) := by
  have hw : Tendsto (fun j => FirstZero.Ball.weight (d (u j)) x)
      atTop (𝓝 (FirstZero.Ball.weight Δ x)) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    exact tendsto_const_nhds.rpow (ha.1.const_mul 2) (.inl (radius_pos (hz i)).ne')
  exact (ha.2 n l _ (injective hx)).sub (hw.mul (ha.2 n l x hx))

theorem Matches.patch (h : Matches A d) (hu : Tendsto u atTop atTop)
    (ha : Along A d u K Δ) (hn : 4 ≤ n) (he : Even n) (l : Fin n → Fin 2) :
    Local Δ (K n l) := by
  obtain ⟨x, hx, hz, hv⟩ := h n hn he l
  refine ⟨x, hx, hz, ?_⟩
  filter_upwards [hv, near hz, (UniqueCFT.isOpen_distinct_config n).eventually_mem hx] with y hy ha' hi
  exact sub_eq_zero.mp (tendsto_nhds_unique (ha.limit l hi ha') (hy.comp hu))

theorem matches_of_limits
    (h : ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
      ∃ k : ℕ → ℕ, ∃ K Δ, Along A d (u ∘ k) K Δ ∧ Conformal K Δ) :
    Matches A d := by
  intro n _ _ l
  obtain ⟨x, hx⟩ := ordered_nonempty n
  have hz : Away x := fun i e => (hx i).1.ne' (congrFun e 0)
  refine ⟨x, ordered_injective hx, hz, ?_⟩
  filter_upwards [near hz, (ordered_open n).eventually_mem hx] with y h₀ hy
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  obtain ⟨k, K, Δ, ha, hc⟩ := h u hu
  have he : K n l (positions y) = FirstZero.Ball.weight Δ y * K n l y :=
    (hc n l y (ordered_injective hy)).2 h₀
  exact ⟨k, (sub_eq_zero.mpr he) ▸ ha.limit l (ordered_injective hy) h₀⟩

theorem Local.tested (hi : Local Δ (Magnetic.kernel Q n l))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) : Ward.Tested Q Δ l := by
  obtain ⟨_, _, hr, hk, ha⟩ := Magnetic.reconstructs hν hS hp hQ
  apply (Ward.tested_iff_germ hr.1 hk l).mpr
  apply hi.germ (fun x hx => (ha n l x hx).differentiableAt)
  intro x hx b
  simpa only [Matrix.one_mulVec] using Projection.rigid hr hk l hx (Q := 1) (by simp) b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
end
