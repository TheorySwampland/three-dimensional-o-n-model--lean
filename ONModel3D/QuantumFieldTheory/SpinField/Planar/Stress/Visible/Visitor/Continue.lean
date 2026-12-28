module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Law

/-!
# Continuing local flux laws from a plane to a punctured domain

A common translation leaves every separation among the magnetic
points and the translated cutoff unchanged. Analytic continuation
along a ray yields the identities back at the original locations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading)

variable {m : ℕ} {y : Config 2 m} {p : Point 2} {g : RealTest} {r ρ Δ : ℝ}
    {T : Moving} {F : Reading}

theorem split_direction (i : Fin m) (u : Point 2) :
    (Pi.single i u : Config 2 m) =
      ∑ j : Fin 3, u j • Pi.single i (axis j : Point 2) := by
  ext a b
  by_cases e : a = i
  · subst a
    simp [Finset.sum_apply, axis, Pi.single_apply]
  · simp [Finset.sum_apply,e]

theorem analytic_legAction {H : Config 2 m → ℝ} (h : AnalyticAt ℝ H y)
    (i : Fin m) (a : Fin 3) (Δ : ℝ) :
    AnalyticAt ℝ (fun z => legAction Δ H z i a) y := by
  have he (z : Config 2 m) :
      legAction Δ H z i a =
        (∑ j : Fin 3, WardFlux.specialField (z i) a j *
          fderiv ℝ H z (Pi.single i (axis j))) + 2 * Δ * z i a * H z := by
    rw [legAction,split_direction,map_sum]
    simp only [map_smul,smul_eq_mul]
  have hi : AnalyticAt ℝ (fun z : Config 2 m => z i) y :=
    (ContinuousLinearMap.proj i : Config 2 m →L[ℝ] Point 2).analyticAt _
  simp_rw [he]
  refine AnalyticAt.add (Finset.analyticAt_fun_sum _ fun j _ => ?_) ?_
  · exact ((special_analytic a j (y i)).comp (f := fun z : Config 2 m => z i) hi).mul
      (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (axis j) : Config 2 m)).analyticAt _).comp
        h.fderiv)
  · exact (analyticAt_const.mul
      (((ContinuousLinearMap.proj a : Point 2 →L[ℝ] ℝ).analyticAt _).comp hi)).mul h

theorem continue_flux (h : Regular T) (l : Fin m → Fin 2)
    (a : Fin 3) (hy : Function.Injective (withCenter y))
    (hp : r < radius p) (hg : Inside g p r) (hn : ∀ i, y i ∉ rim g)
    {J : Config 2 m → ℝ} (hJ : ∀ z, Function.Injective (withCenter z) → AnalyticAt ℝ J z)
    (h₀ : ∀ v : Point 2, (∀ i, shift v y i ∈ above ρ) →
      (∀ x, radius (x - (p + v)) ≤ r → x ∈ above ρ) →
      localFlux T l (shift v y) (move v g) a = J (shift v y)) :
    localFlux T l y g a = J y := by
  obtain ⟨v,hv,hv'⟩ := free_drift hp hy
  have hm := (centered_iff.mp hy).1
  let U (t : ℝ) := localFlux T l (shift (t • v) y) (move (t • v) g) a
  let V (t : ℝ) := J (shift (t • v) y)
  have ht (t : ℝ) : AnalyticAt ℝ (fun s : ℝ => s • v) t :=
    analyticAt_id.smul analyticAt_const
  have hu : AnalyticOnNhd ℝ U (Set.Ici 0) := by
    intro t hₜ
    obtain ⟨h₁,h₂⟩ := hv' t hₜ
    exact (h.flux_analytic l a hg.compact_rim (on_rim hm h₂ h₁ hg hn)).comp
      (f := fun s : ℝ => s • v) (ht t)
  have hw : AnalyticOnNhd ℝ V (Set.Ici 0) := by
    intro t hₜ
    have ha := hJ _ (shift_withCenter hm (hv' t hₜ).2)
    exact (ha.comp (f := fun w => shift w y) (shift_analytic y _)).comp
      (f := fun s : ℝ => s • v) (ht t)
  obtain ⟨s,hs⟩ := eventually_atTop.1 (eventually_above hv ρ y p r)
  obtain ⟨t,ht₀,ht'⟩ := exists_gt (max 0 s) |>.imp fun _ h => max_lt_iff.mp h
  have he : U =ᶠ[𝓝 t] V := by
    filter_upwards [Ioi_mem_nhds ht'] with z hz
    exact h₀ _ (hs z (le_of_lt hz)).1 (hs z (le_of_lt hz)).2
  have hfinal := hu.eqOn_of_preconnected_of_eventuallyEq hw isPreconnected_Ici
    (show t ∈ Set.Ici (0:ℝ) from ht₀.le) he (show 0 ∈ Set.Ici (0:ℝ) from le_rfl)
  simpa only [U,V,zero_smul,shift_zero,move_zero] using hfinal

theorem Law.punctured (h : Law (above ρ) Δ F T) (ht : Regular T)
    (hf : ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m),
      Function.Injective (withCenter y) → AnalyticAt ℝ (F m l) y) :
    Law Visitor.punctured Δ F T := by
  constructor
  · intro m l y hy hz a g p r hr hp hg hy'
    have hn (i) : y i ∉ rim g := fun hi =>
      (not_lt.mpr (hy' i).le) (hg (rim_subset _ hi))
    refine continue_flux (ρ := ρ) ht l a (centered_iff.mpr ⟨hy,hz⟩)
      (avoids_iff.mp hp) hg hn (J := fun _ => 0) (fun _ _ => analyticAt_const) ?_
    intro v hyv hv
    apply h.empty l _ (shift_injective hy v) hyv a _ _ _ hr hv (hg.move v)
    intro i
    simpa only [shift,displacement] using hy' i
  · intro m l y hy hz i a g p r hr hp hg h₁ hy'
    have hn (j) : y j ∉ rim g := by
      by_cases he : j = i
      · subst j
        exact outside_rim h₁
      · exact fun hj => (not_lt.mpr (hy' j he).le) (hg (rim_subset _ hj))
    refine continue_flux (ρ := ρ) ht l a (centered_iff.mpr ⟨hy,hz⟩)
      (avoids_iff.mp hp) hg hn (J := fun z => legAction Δ (F m l) z i a)
      (fun z h => analytic_legAction (hf l z h) i a Δ) ?_
    intro v hyv hv
    apply h.leg l _ (shift_injective hy v) hyv i a _ _ _ hr hv (hg.move v) (move_one h₁ v)
    intro j hj
    simpa only [shift,displacement] using hy' j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
