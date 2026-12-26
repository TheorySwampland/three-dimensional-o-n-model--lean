module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Zoom.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Shift.Support
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Motion

/-! Fit both compact windows into a given nonempty open set by one
dilation and one translation. Local agreement applies to the two
cluster laws obtained on the rescaled meshes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify

open Critical Collision Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {d : Spacing} {Δ : ℝ}
    {V : Set (Point 2)} {A : Source}

private theorem fit (ho : IsOpen V) (hne : V.Nonempty) (ha : SupportedIn Set.univ A) :
    ∃ (r : Spacing) (x : Point 2), SupportedIn V (Local.shift x (rescale r A)) := by
  obtain ⟨x,hx⟩ := hne
  have hc : Continuous (fun p : ℝ × Point 2 => p.1 • p.2 + x) :=
    (continuous_fst.smul continuous_snd).add continuous_const
  have hv : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, ∀ y ∈ tsupport ⇑(A i), t • y + x ∈ V := by
    refine eventually_all.mpr fun i =>
      (ha i).2.1.isCompact.eventually_forall_of_forall_eventually fun y _ => ?_
    exact (hc.tendsto _).eventually (ho.mem_nhds (by simpa using hx))
  obtain ⟨t,ht,hs⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hv.filter_mono nhdsWithin_le_nhds)).exists
  let r : Spacing := ⟨t⁻¹, inv_pos.mpr ht⟩
  refine ⟨r,x,fun i => ?_⟩
  have hk : HasCompactSupport ⇑(rescale r A i) :=
    ((ha i).2.1.comp_smul r.property.ne').smul_left (f := fun _ => r.val ^ 3)
  refine ⟨fun y => mul_nonneg (pow_nonneg r.property.le _) ((ha i).1 _),
    hk.comp_homeomorph (Homeomorph.subRight x), ?_⟩
  have hsub : tsupport ⇑(rescale r A i) ⊆ (fun y => r.val • y) ⁻¹' tsupport ⇑(A i) :=
    (tsupport_mul_subset_right (f := fun _ => r.val ^ 3)
      (g := ⇑(A i) ∘ (fun y => r.val • y))).trans
      (tsupport_comp_subset_preimage _ (continuous_const_smul _))
  intro y hy
  have hu := hs i (r.val • (y - x)) (hsub (Local.shift_support x (rescale r A i) hy))
  simpa only [smul_smul, show t * r.val = 1 from mul_inv_cancel₀ ht.ne',
    one_smul, sub_add_cancel] using hu

private theorem coefficient_shift (h : Regular ν (adjust d (probeUnit ν S p)) Δ)
    (hS : IsRawField S) (hp : p ≠ 0) {μ : FieldLaw 2} (hm : μ ∈ Orbit.cluster ν S p d)
    (x : Point 2) (A : Source) (k : ℕ) :
    coefficient μ (Local.shift x A) k = coefficient μ A k := by
  have he := Orbit.moment_translate (Orbit.regular_cluster h.free hS hp hm).products
    (Orbit.reconstruct h.free hS hp hm) x (List.replicate k (A 0)) (List.replicate k (A 1))
  simp only [List.map_replicate] at he
  simp only [coefficient,Local.shift,he]

theorem global_agreement (h : Regular ν (adjust d (probeUnit ν S p)) Δ)
    (hS : IsRawField S) (hp : p ≠ 0) (ho : IsOpen V) (hne : V.Nonempty)
    (he : ∀ μ ∈ Orbit.cluster ν S p d, ∀ η ∈ Orbit.cluster ν S p d, Agrees μ η V) :
    ∀ μ ∈ Orbit.cluster ν S p d, ∀ η ∈ Orbit.cluster ν S p d, Agrees μ η Set.univ := by
  intro μ hm η hn A ha k
  obtain ⟨r,x,hx⟩ := fit ho hne ha
  obtain ⟨ρ,hρ,hμ⟩ := cluster_zoom h hS hp hm r
  obtain ⟨σ,hσ,hη⟩ := cluster_zoom h hS hp hn r
  have hh := he ρ hρ σ hσ _ hx k
  rw [coefficient_shift h hS hp hρ,coefficient_shift h hS hp hσ] at hh
  rw [hμ A k,hη A k,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify
