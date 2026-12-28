module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Action

/-! # Two independent fluxes in one separated word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Visitor (unitShell compact_unitShell)
open scoped Topology ContDiff

variable {ι : Type} {n : ℕ → ℕ} {V : ι → PointSource n}
    {i : ι} {τ : Fin 3 × Fin 3 → ι} {A : Point 2 → Tensor} {k : ℕ}
    {t p : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {H : PointSource.Collection ι} {m : ℕ}


variable {j : ℕ} {s : ℝ} {D : Point 2 → Tensor} {k' : ℕ}
    {i' : ι} {τ' : Fin 3 × Fin 3 → ι}

theorem swap (z w : Site) (a b : Fin 3) (v : Site) (X : Observable)
    (l : Fin m → ι) (x : Fin m → Site) :
    pairing ν z (atom V i τ j a b v) (shift w X * spectators V l j x) =
      pairing ν w X (spectators V (Fin.cons (τ (a,b)) (Fin.cons i l)) j
        (Fin.cons (z+v) (Fin.cons z x))) := by
  rw [pairing, pairing, shift_atom]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [spectators, boxWord, Pi.mul_apply, shift, Function.comp_apply]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  change (shift z ((V i).X j) σ * shift (z+v) ((V (τ (a,b))).X j) σ) *
    (shift w X σ * spectators V l j x σ) =
    shift w X σ * (shift (z+v) ((V (τ (a,b))).X j) σ *
      (shift z ((V i).X j) σ * spectators V l j x σ))
  ring

def two (H : PointSource.Collection ι)
    (i : ι) (τ : Fin 3 × Fin 3 → ι) (A : Point 2 → Tensor) (k : ℕ) (t : ℝ) (q : Point 2)
    (i' : ι) (τ' : Fin 3 × Fin 3 → ι) (D : Point 2 → Tensor) (k' : ℕ) (s : ℝ) (r : Point 2)
    {m : ℕ} (l : Fin m → ι) (y : Config 2 m) : ℝ :=
  integrate A k t (fun a b u => atPoint H i' τ' D k' s r
    (Fin.cons (τ (a,b)) (Fin.cons i l)) (Fin.cons (q+t • u) (Fin.cons q y)))

theorem both (z w : Site) (l : Fin m → ι) (x : Fin m → Site) :
    pairing ν z (F V i τ A k t j) (shift w (F V i' τ' D k' s j) * spectators V l j x) =
      quadrature A k t (n j) (fun a b v =>
        pairing ν w (F V i' τ' D k' s j)
          (spectators V (Fin.cons (τ (a,b)) (Fin.cons i l)) j
            (Fin.cons (z+v) (Fin.cons z x)))) := by
  have hY : IsBoundedObservable (shift w (F V i' τ' D k' s j) * spectators V l j x) :=
    ((bounded V i' τ' D k' s j).translate w).mul (spectators_bounded ..)
  rw [pairing_F hY]
  simp_rw [swap]

/-- Both inner words, their radii and velocities, and all the exterior slots
are independent. The assumption is separation of the two closed shells. -/
theorem double_limit (hn : Tendsto n atTop atTop) (h : PointSource.Joint ν V H)
    (ht : 0 < t) (hA : ContinuousOn A unitShell) (k : ℕ) (i : ι) (τ : Fin 3 × Fin 3 → ι)
    (hs : 0 < s) (hD : ContinuousOn D unitShell) (k' : ℕ) (i' : ι) (τ' : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) {β : ℕ → ℕ} (hβ : Tendsto β atTop atTop)
    {z w : ℕ → Site} {x : ℕ → Fin m → Site} {q r : Point 2} {y : Config 2 m}
    (hz : Tendsto (fun j => position (mesh (n (β j))) (z j)) atTop (𝓝 q))
    (hw : Tendsto (fun j => position (mesh (n (β j))) (w j)) atTop (𝓝 r))
    (hx : Tendsto (fun j => position (mesh (n (β j))) ∘ x j) atTop (𝓝 y))
    (hy : ∀ u ∈ unitShell, ∀ v ∈ unitShell,
      Function.Injective (Fin.cons (r+s • v) (Fin.cons r (Fin.cons (q+t • u) (Fin.cons q y))))) :
    Tendsto (fun j => pairing ν (z j) (F V i τ A k t (β j))
      (shift (w j) (F V i' τ' D k' s (β j)) * spectators V l (β j) (x j)))
      atTop (𝓝 (two H i τ A k t q i' τ' D k' s r l y)) := by
  simp_rw [both]
  refine quadrature_limit (hn.comp hβ) ht hA k ?_
  intro γ hγ v u _ hu hv a b
  let φ := β ∘ γ
  have hφ : Tendsto φ atTop atTop := hβ.comp hγ
  let Z := fun j => z (γ j) + location t (n (φ j)) (v j)
  let X : ℕ → Fin (m+2) → Site := fun j => Fin.cons (Z j) (Fin.cons (z (γ j)) (x (γ j)))
  have he : Tendsto (fun j => position (mesh (n (φ j))) ∘ X j) atTop
      (𝓝 (Fin.cons (q+t • u) (Fin.cons q y))) := by
    simp only [X, Stencil.position_cons]
    exact Stencil.tendsto_cons (tendsto_center (hn.comp hφ) (hz.comp hγ) hv t)
      (Stencil.tendsto_cons (hz.comp hγ) (hx.comp hγ))
  exact center_limit hn h hs hD k' i' τ' (Fin.cons (τ (a,b)) (Fin.cons i l))
    hφ (z := w ∘ γ) (hw.comp hγ) he (hy u hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Flux
end
