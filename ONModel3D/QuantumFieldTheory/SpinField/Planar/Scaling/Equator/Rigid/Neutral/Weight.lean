module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Channel

/-! The short dipole reads the inversion weight at every even order
on the same cluster. Its radius is chosen after the original
configuration, so it can compensate an arbitrary radial product. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction Collision Filter NonGaussian
open QFTInfra.Foundation (Point Config)
open Reflect (channel injective)
open Fuse (pair prepend extend)
open UniqueCFT.Kelvin (positions inv_bijective)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {n : ℕ} {Δ : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hu : 0 < line Q 1)

include hν hS hp hQ hu

theorem Mirror.inverts (h : Mirror (normalizedKernel Q) (n+2))
    (hd : ∀ s : ℝ, 0 < s →
      Tendsto (fun t => line Q (s * t) / line Q t) (𝓝[>] 0) (𝓝 (s ^ (-2 * Δ)))) :
    Fuse.Inverts (normalizedKernel Q) Δ n := by
  intro σ x hi hx
  have hs : 0 < size x := Finset.prod_pos fun i _ => radius_pos (hx i)
  have hr := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  obtain ⟨a,ha,ha',hf⟩ := sphere_away x hr
  have h₀ : a ≠ 0 := by
    intro he
    have hh : 0 < radius a := ha.symm ▸ hr
    simp [he, radius] at hh
  have ht : Tendsto id (𝓝[≠] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ b in 𝓝[≠] a, a ≠ b :=
    by filter_upwards [self_mem_nhdsWithin] with _ hb; exact Ne.symm hb
  have hm : ∀ᶠ b in 𝓝[≠] a, ∀ i, b ≠ x i :=
    eventually_all.mpr fun i => ht.eventually (eventually_ne_nhds (ha' i))
  obtain ⟨h₁,h₂⟩ := opposite_limits hν hS hp hQ hu σ hi h₀ ha' ht hn
  have hr' := (hd _ hs).comp (Fuse.radius_limit a)
  have he : channel (normalizedKernel Q) σ (positions x) * (size x ^ (-2 * Δ)) =
      channel (normalizedKernel Q) σ x := by
    refine tendsto_nhds_unique_of_frequently_eq (h₂.mul hr') h₁ ?_
    refine (hf.and_eventually (hn.and hm)).mono ?_
    rintro b ⟨hb,hne,hb'⟩
    have hv := h (extend σ) _ (complete_surface hs hi rfl ha hb hne ha' hb')
    have hI := UniqueCFT.Kelvin.inv_bijective.1.ne hne
    have ht' := two_positive hν hS hp hQ hu (Matrix.injective_pair_iff_ne.mpr hI)
    rw [two_channel hν (Visible.samples hν hS hp hu hQ) hI] at ht'
    simp only [id_eq, Function.comp_apply]
    rw [hv, ← inverted_ratio hν hS hp hQ hu hs ha hb hne, div_mul_div_cancel₀ ht'.ne']
  have hw : FirstZero.Ball.weight Δ x = size x ^ (2*Δ) :=
    Real.finsetProd_rpow Finset.univ (fun i => radius (x i)) (fun _ _ => Real.sqrt_nonneg _) _
  rw [hw, ← he, neg_mul, Real.rpow_neg hs.le, mul_left_comm,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hs _).ne', mul_one]

theorem weights_of_mirrors
    (h : ∃ᶠ m in atTop, ∀ x : Config 2 (m+m), Surface x → entry Q (positions x) = entry Q x) :
    ∃ Δ : ℝ, ∀ k : ℕ, Even k → Fuse.Inverts (normalizedKernel Q) Δ k := by
  obtain ⟨Δ,hd⟩ := (mirror_of_sparse hν hS hp hQ hu h (by decide : Even 4)).power hν hS hp hQ hu
  exact ⟨Δ,fun k hk => (mirror_of_sparse hν hS hp hQ hu h
    (hk.add (by decide : Even 2))).inverts hν hS hp hQ hu hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
