module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Offset

/-!
# Transport of a local charge to any marked point

Translate the test together with the surrounding word. Local agreement
at the origin then determines the centered charge at every insertion.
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

open Tier.Ward (Velocity)
open Grading (Action)

variable {p : Point 2} {g : Point 2 → ℝ} {E : Type} [AddCommGroup E] [Module ℝ E]
    {ρ : E → ι} {A : Action E}

theorem Isolates.shift {i : Fin m} (hg : Isolates y i g) (p : Point 2) :
    Isolates (fun j => y j-p) i (fun w => g (w+p)) := by
  have ht (j : Fin m) : Tendsto (fun w : Point 2 => w+p) (𝓝 (y j-p)) (𝓝 (y j)) := by
    simpa only [sub_add_cancel] using
      (show Continuous (fun w : Point 2 => w+p) from continuous_id.add continuous_const).tendsto
        (y j-p)
  exact ⟨hg.smooth.comp (contDiff_id.add contDiff_const),
    hg.compact.comp_homeomorph (Homeomorph.addRight p),hg.here.comp_tendsto (ht i),
    fun j hj => (hg.there j hj).comp_tendsto (ht j)⟩

theorem Adjoins.center (hA : Adjoins H τ ρ A) (hH : PointSource.Joint ν Y H)
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (v : Velocity) (x : E) (l : Fin m → ι)
    (hi : Function.Injective (Fin.cons p y)) (hg : Isolates (Fin.cons p y) 0 g) :
    charge H τ (Fin.cons (ρ x) l) (Fin.cons p y) (fun w => v.field (w-p)) g =
      H (m+1) (Fin.cons (ρ (v.act A x)) l) (Fin.cons p y) := by
  let z := fun j => y j - p
  have he : (fun j => withCenter z j + p) = Fin.cons p y := by
    funext j
    cases j using Fin.cases <;> simp [withCenter,z]
  have hs : (fun j => (Fin.cons p y : Config 2 (m+1)) j - p) = withCenter z := by
    funext j
    rw [← he,add_sub_cancel_right]
  have hz : Function.Injective (withCenter z) := by
    intro a b hab
    apply hi
    rw [← he]
    exact congrArg (fun w => w + p) hab
  have hf := hg.shift p
  rw [hs] at hf
  have ho := offset (τ := τ) hH hν hn (Fin.cons (ρ x) l) hz v.field hf.flat p
  have hu : (fun w => g (w - p + p)) = g := by
    funext w
    rw [sub_add_cancel]
  rw [he,hu] at ho
  have hd := hH.offset hν hn (Fin.cons (ρ (v.act A x)) l) hz p
  rw [he] at hd
  rw [ho,hd]
  refine hA v x l hz _ hf.smooth hf.compact ?_ ?_
  · simpa only [withCenter,Fin.cons_zero] using hf.here
  intro a
  simpa only [withCenter,Fin.cons_succ] using hf.there a.succ (Fin.succ_ne_zero _)

theorem Adjoins.atPoint (hA : Adjoins H τ ρ A) (hH : PointSource.Joint ν Y H)
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (v : Velocity) (x : E) (l : Fin m → ι)
    (hi : Function.Injective (Fin.cons p y)) (hr : 0 < r)
    (hy : ∀ j, 2*r < radius (y j - p)) :
    Flux.atPoint H (ρ x) τ (weight v.field Visitor.cutoff) v.degree r p l y =
      H (m+1) (Fin.cons (ρ (v.act A x)) l) (Fin.cons p y) := by
  rw [← charge_atPoint H τ (ρ x) l p y hr (fun q _ w => v.homogeneous q w)]
  exact hA.center hH hν hn v x l hi (isolates_head hr hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
