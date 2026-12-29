module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Projection

/-! Restrict the test family to a closed invariant sector. Adding
zero readings for its orthogonal complement retains all the original
measurements and forces each representing vector into the sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Uniqueness.Rank.Radial.Projection (Separates project project_pair)
open scoped Topology InnerProductSpace

open Magnify (Ready Rate)
open Correlation (tick tick_unit tick_add)
open Stress.Fixed.Construction.Trim (clip clip_error)

variable {L : ℕ → Row} {G : ℝ → ℝ} {H : Dipole} {r S z : ℕ → ℝ}
    {Δ p C M K : ℝ} {n j k : ℕ}

open Stress.Insertion.Radial hiding Band
open Correlation (tick tick_unit)
variable {U : ScalarStressKernel 2 (Fin 2)} {F : Type} [AddCommGroup F] [Module ℝ F]
    {f : F →ₗ[ℝ] Space U Δ} {R : ℕ → ℕ → F →ₗ[ℝ] ℝ} {J : ℝ}

variable {V : Submodule ℝ (Space U Δ)} {w y : Space U Δ}
    (hc : U.IsConformal (fun _ => Δ)) (ho : BoundedOrbit U Δ)
    (hv : IsClosed (V : Set (Space U Δ)))
    (hi : ∀ t, UnitRadius t → ∀ x ∈ V, flow U Δ t x ∈ V)

include hc ho hv hi in
theorem discard (hw : w ∈ V) (hy : y ∈ Vᗮ)
    (hs : w+y ∈ (Stress.Insertion.Radial.Band U Δ J)ᗮ) :
    w ∈ (Stress.Insertion.Radial.Band U Δ J)ᗮ := by
  have hm := Energy.cut_mem hc ho J w
  have hz := hs _ hm
  rw [inner_add_right,hy _ (Energy.cut_invariant hc ho J hv hi hw),add_zero] at hz
  have hp := Energy.cut_perp hc ho J w
  have hh := hp _ hm
  rw [inner_sub_right,hz,zero_sub,neg_eq_zero,inner_self_eq_zero] at hh
  rwa [hh,sub_zero] at hp

include hc ho hv hi in
theorem sector (hf : ∀ A, f A ∈ V) (hs : Separates V f)
    (hn : Nested f R) (h : Trial L G H r S z Δ p C M K n)
    (hr : Recovery L G H r S z f R) (hp : 0 < p) (hgap : p < 4*Δ)
    (hb : ∀ J, FiniteDimensional ℝ (Stress.Insertion.Radial.Band U Δ J)) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → Space U Δ) (J : ℝ), StrictMono φ ∧
      Represents f R φ u ∧ Wedge.Inverse U Δ J p (u 0) tick u ∧ ∀ j, u j ∈ V := by
  obtain ⟨d,hd,hpay⟩ := slope hp hgap
  let J : ℝ := p + d*p + 1
  let g := f.coprod Vᗮ.subtype
  let T (j i : ℕ) := (R j i).comp (LinearMap.fst ℝ F Vᗮ)
  have hs' : Separates (Stress.Insertion.Radial.Band U Δ J) g := by
    intro x _ hx
    have hv' : x ∈ V := by
      rw [← hv.submodule_topologicalClosure_eq,← Submodule.orthogonal_orthogonal_eq_closure]
      intro y hy
      simpa [g] using hx (0,⟨y,hy⟩)
    exact hs _ hv' fun A => by simpa [g] using hx (A,0)
  have hn' : Nested g T := by
    rintro j ⟨A,y⟩
    obtain ⟨B,hB,he⟩ := hn j A
    have hy : flow U Δ (tick 1) y.val ∈ Vᗮ := by
      intro x hx
      rw [← flow_symm hc ho (tick_unit _)]
      exact y.property _ (hi _ (tick_unit _) _ hx)
    refine ⟨(B,⟨_,hy⟩),?_,he⟩
    simp [g,hB]
  have hh : ∀ j A, g A ∈ (Stress.Insertion.Radial.Band U Δ J)ᗮ →
      Tendsto (fun i => T j i A) atTop (𝓝 0) := by
    rintro j ⟨A,y⟩ hy
    exact high h hr hc ho hd hpay (by unfold J; positivity : 0 ≤ J)
      (lt_add_one _) j A (discard hc ho hv hi (hf A) y.property hy)
  obtain ⟨φ,u,hφ,hu,hw⟩ := orbit hc ho hs' hn' (hb J) (p := p) (fun A =>
    bounded h hr A.1) hh
  refine ⟨φ,u,J,hφ,?_,hw,?_⟩
  · intro j A
    simpa [T,g] using hu j (A,0)
  intro j
  rw [← hv.submodule_topologicalClosure_eq,← Submodule.orthogonal_orthogonal_eq_closure]
  intro y hy
  rw [real_inner_comm]
  refine tendsto_nhds_unique ?_ (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
  simpa [T,g] using hu j (0,⟨y,hy⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion
end
