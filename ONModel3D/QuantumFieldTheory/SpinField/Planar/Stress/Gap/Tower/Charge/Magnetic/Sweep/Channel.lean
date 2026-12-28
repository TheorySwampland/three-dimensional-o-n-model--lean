module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Sweep.Contour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Linear

/-!
# Flux against a moving list of external sites

The active label can denote any local cubic tensor component. At each
fixed contour radius the mesh limit uses the joint kernel, including
when two of the passive sites are a pair of magnetic endpoints.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule physical width Compatible)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ} {u t : ℝ} {q : Fin 3 × Fin 3}

namespace Sweep

open Visitor (unitShell)
open Visitor.Global (window)
open WardFlux.Single (Killing)

variable {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {σ : Fin 2 → ι} {κ τ : Fin 3 × Fin 3 → ι} {y : ι} {A : Point 2 → Tensor}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r δ : ℝ}

def channel (ν : ProbabilityMeasure (SpinConfiguration 2)) (Y : ι → PointSource n)
    (κ : Face → ι) (l : Fin m → ι) (j : ℕ) (x : Fin m → Site) : Flux.Channels Site :=
  fun a b w => PointSource.reading ν Y (Fin.cons (κ (a,b)) l) j (Fin.cons w x)

theorem word_limit (hn : Tendsto n atTop atTop) (hj : PointSource.Joint ν Y H)
    (hr : 0 < r) (hV : ContDiff ℝ ∞ V) (hv : ∀ t : ℝ, 0 < t → ∀ x, V (t • x) = t • V x)
    (κ : Face → ι) (l : Fin m → ι) {x : ℕ → Fin m → Site} {p : Config 2 m}
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 p))
    (hi : ∀ u ∈ unitShell, Function.Injective (Fin.cons (r • u) p)) :
    Tendsto (fun j => Flux.quadrature (weight V Visitor.cutoff) 1 r (n j)
      (channel ν Y κ l j (x j))) atTop (𝓝 (charge H κ l p V (window 0 hr))) := by
  rw [charge_scale H κ l p hr (k := 1) (fun t ht x => by rw [pow_one,hv t ht])]
  let G := fun j => channel ν Y κ l j (x j)
  let f := fun a b u => H (m+1) (Fin.cons (κ (a,b)) l) (Fin.cons (r • u) p)
  refine Flux.quadrature_limit hn hr (Charge.weight_continuous hV.continuous).continuousOn
    1 (G := G) (g := f) ?_
  intro β hβ w u _ hu hw a b
  let X (j : ℕ) : Fin (m+1) → Site := Fin.cons (Flux.location r (n (β j)) (w j)) (x (β j))
  have hl : Tendsto (fun j => position (mesh (n (β j))) ∘ X j)
      atTop (𝓝 (Fin.cons (r • u) p)) := by
    simp only [X, Stencil.position_cons]
    exact Stencil.tendsto_cons (Stencil.tendsto_site (a := mesh ∘ n ∘ β)
      (mesh_vanishing.comp (hn.comp hβ)) (tendsto_const_nhds.smul hw)) (hx.comp hβ)
  have h' := hj.converges hβ (Fin.cons (κ (a,b)) l) [] X _ (hi u hu) hl
  rw [one_mul] at h'
  exact h'

def exterior : Config 2 2 := ![0,axis 2]

theorem exterior_inj : Function.Injective exterior := by
  refine Fin.cons_injective_iff.mpr ⟨?_,Function.injective_of_subsingleton _⟩
  rintro ⟨i,he⟩
  fin_cases i
  have hh : (axis 2 : Point 2) = 0 := he
  exact (norm_ne_zero_iff.mp ((Visitor.axis_norm 2).trans_ne one_ne_zero)) hh

theorem clear (hr : 0 < r) (hr' : r < 1/16) (u : Point 2) (hu : u ∈ unitShell) :
    Function.Injective (Fin.cons (r • u) exterior) := by
  have hi : Function.Injective (![axis 2] : Config 2 1) := Function.injective_of_subsingleton _
  have he := Flux.clear_center hr hi (fun a => by
    fin_cases a
    change 2*r < ‖axis (d := 2) 2‖
    rw [Visitor.axis_norm]
    linarith) u hu
  rw [zero_add] at he
  exact he

theorem window_isolates (hr : 0 < r) (hr' : r < 1/16) :
    Isolates exterior 0 (window 0 hr) := by
  refine ⟨Visitor.Global.scaled_smooth .., Visitor.Global.scaled_compact _ hr,
    Visitor.Global.window_center _ hr, ?_⟩
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  change (window 0 hr : Point 2 → ℝ) =ᶠ[𝓝 (axis 2)] fun _ => 0
  refine Visitor.Global.window_zero hr ?_
  rw [sub_zero]
  apply lt_of_lt_of_le _ (Scaling.Collision.norm_le_radius _)
  rw [Visitor.axis_norm]
  linarith

end Sweep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
