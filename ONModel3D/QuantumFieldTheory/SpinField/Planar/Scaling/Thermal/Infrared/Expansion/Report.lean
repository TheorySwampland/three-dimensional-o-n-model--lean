module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Sector

/-! Finite magnetic records at an arbitrary fixed inner radius.
Their matrix elements at that radius can be read by continuous
linear functionals of the initial band vector. -/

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

variable {u : ℕ → Space U Δ} {φ : ℕ → ℕ} {Y : ℕ → ℕ → F → Observable}

theorem coordinate (hc : U.IsConformal (fun _ => Δ)) (ho : BoundedOrbit U Δ)
    (hu : Wedge.Inverse U Δ J p (u 0) tick u) (j : ℕ) (A : Space U Δ) :
    ∃ g : Space U Δ →L[ℝ] ℝ, g (u 0) = ⟪u j,A⟫_ℝ := by
  obtain ⟨B,_,hB,_⟩ := band_restore hc ho (Energy.cut_mem hc ho J A) (tick_unit j)
  have he := Energy.cut_perp hc ho J A (u j) (hu.band j)
  rw [inner_sub_right,sub_eq_zero] at he
  refine ⟨innerSL ℝ B,?_⟩
  rw [innerSL_apply_apply,real_inner_comm,he,← hB,← flow_symm hc ho (tick_unit j),hu.restore]

/-- The same fixed family is available at every dyadic radius. A
bounded linear combination is all that is required of the approximating
table, with coefficients free to vary along the lattice row. -/
def Reports (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (r S z : ℕ → ℝ)
    (Y : ℕ → ℕ → F → Observable) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ) : Prop :=
  (∀ j A, ∀ᶠ i in atTop,
    pairing (L i).state (layer L G H r S z j 1 i) (Y j i A) = R j i A) ∧
  ∀ j, ∀ (δ : ℝ) (hδ : 0 < δ), ∀ T > (0:ℝ), ∀ ε > (0:ℝ),
    ∃ (N : ℕ) (A : Fin N → F) (a : ℕ → Fin N → ℝ),
      (∀ i m, |a i m| ≤ 1) ∧
      (∀ i σ, |(∑ m, a i m • Y j i (A m) : Observable) σ| ≤ 1) ∧
      ∀ᶠ i in atTop, |pairing (L i).state (clipped T (layer L G H r S z j 1 i))
        (score (layer L G H r S z j 64 i) hδ) -
        pairing (L i).state (clipped T (layer L G H r S z j 1 i))
          (∑ m, a i m • Y j i (A m))| ≤ ε

theorem Reports.record (h : Reports L G H r S z Y R)
    (hc : U.IsConformal (fun _ => Δ)) (ho : BoundedOrbit U Δ)
    (hu : Wedge.Inverse U Δ J p (u 0) tick u) (hφ : StrictMono φ)
    (hr : Represents f R φ u) (j : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    Record (Row.state ∘ (L ∘ φ)) (layer (L ∘ φ) G H (r ∘ φ) (S ∘ φ) (z ∘ φ) j 1)
      (fun i => score (layer (L ∘ φ) G H (r ∘ φ) (S ∘ φ) (z ∘ φ) j 64 i) hδ) (u 0) := by
  intro T hT ε hε
  obtain ⟨N,A,a,ha,hY,hE⟩ := h.2 j δ hδ T hT ε hε
  refine ⟨N,fun m i => Y j (φ i) (A m),a ∘ φ,fun _ => ha _,fun _ => hY _,?_,
    hφ.tendsto_atTop.eventually hE⟩
  intro m
  obtain ⟨g,hg⟩ := coordinate hc ho hu j (f (A m))
  exact ⟨g,hg.symm ▸ (hr j (A m)).congr'
    ((hφ.tendsto_atTop.eventually (h.1 j (A m))).mono fun _ hi => hi.symm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion
end
