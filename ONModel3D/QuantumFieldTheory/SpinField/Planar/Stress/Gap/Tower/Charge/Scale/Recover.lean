module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Adjoins

/-!
# Recovering a local action from small shells

For any fixed spectator word, take one shell isolating the origin
and having the required value. Conservation then allows any smooth
test with the same germs at all insertions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι} {m : ℕ} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {r : ℝ} {k : ℕ}

open Visitor (unitShell compact_unitShell)
open Visitor.Global (window window_center window_zero scaled_smooth scaled_compact)
open WardFlux.Single (Killing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
    {Y : ι → PointSource n} {t s h : ℝ}

open Visitor.Global (scaled)
open Tier.Ward (Velocity)
open Grading (Action)

variable {i j : ι} {v : Velocity} {E : Type} [AddCommGroup E] [Module ℝ E]
    {ρ : E → ι} {A : Action E}

theorem Empty.of_result (hE : Empty H τ) (hH : PointSource.Joint ν Y H)
    (l : Fin m → ι) (hi : Function.Injective (withCenter y))
    (he : ∀ᶠ r : ℝ in 𝓝[>] 0,
      Flux.result H i τ (weight v.field Visitor.cutoff) v.degree r l y =
        H (m+1) (Fin.cons j l) (withCenter y))
    (g : Point 2 → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (ho : g =ᶠ[𝓝 0] fun _ => 1) (hf : ∀ a, g =ᶠ[𝓝 (y a)] fun _ => 0) :
    charge H τ (Fin.cons i l) (withCenter y) v.field g =
      H (m+1) (Fin.cons j l) (withCenter y) := by
  have hg' : Isolates (withCenter y) 0 g := by
    refine ⟨hg,hc,?_,?_⟩
    · simpa only [withCenter,Fin.cons_zero] using ho
    intro a ha
    cases a using Fin.cases with
    | zero => exact (ha rfl).elim
    | succ a => simpa only [withCenter,Fin.cons_succ] using hf a
  have hp' : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
  obtain ⟨q,hp,hs,heq⟩ := (hp'.and ((isolated_small hi 0).and he)).exists
  have hs' : Isolates (withCenter y) 0 (scaled 0 q) := by
    simpa only [withCenter,Fin.cons_zero] using hs
  refine (hE.equal hH (Fin.cons i l) hi v.smooth v.killing hg' hs').trans ?_
  exact (charge_result H τ i l y hp (fun u _ x => v.homogeneous u x)).trans heq

theorem Adjoins.result (hA : Adjoins H τ ρ A)
    (v : Velocity) (x : E) (l : Fin m → ι)
    (hi : Function.Injective (withCenter y)) (hr : 0 < r)
    (hy : ∀ a, 2*r < radius (y a)) :
    Flux.result H (ρ x) τ (weight v.field Visitor.cutoff) v.degree r l y =
      H (m+1) (Fin.cons (ρ (v.act A x)) l) (withCenter y) := by
  rw [← charge_result H τ (ρ x) l y hr (fun q _ w => v.homogeneous q w)]
  exact hA v x l hi _ (scaled_smooth 0 r) (scaled_compact 0 hr) (window_center 0 hr)
    (fun a => window_zero hr (by simpa only [sub_zero] using hy a))

theorem Empty.adjoins (hE : Empty H τ) (hH : PointSource.Joint ν Y H)
    (he : ∀ (v : Velocity) (x : E) {m : ℕ} (l : Fin m → ι) {y : Config 2 m},
      Function.Injective (withCenter y) → ∀ᶠ r : ℝ in 𝓝[>] 0,
        Flux.result H (ρ x) τ (weight v.field Visitor.cutoff) v.degree r l y =
          H (m+1) (Fin.cons (ρ (v.act A x)) l) (withCenter y)) :
    Adjoins H τ ρ A := by
  intro v x m l y hi
  exact hE.of_result hH l hi (he v x l hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
