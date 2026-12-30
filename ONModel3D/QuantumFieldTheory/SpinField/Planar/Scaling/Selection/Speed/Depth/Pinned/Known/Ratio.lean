module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Local
import all ONModel3D.StatisticalMechanics.FiniteDLR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional densities given a finite set of spins. Two such densities
have mean likelihood ratio at most one, a surrounding set of known spins
gives the local Gibbs density, and the energy of the observed bonds bounds
the density from both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read continuous_read updates_kernel)
open LayerBridge.Surface (InRegion updates_iff inRegion_of_gibbs)
open Stress.Fixed.Construction.Displacement.Report.Layer
open Scaling.Equator.Window.Ramp.Budget (actual positive continuous_actual)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {J U N A : Finset Site} {g : Ω → ℝ} {σ : Ω}

/-- A competing density of U which reads only J besides U. -/
theorem known_ratio (hν : InRegion betaChi (J ∪ U) ν) (hd : Disjoint J U) (hg : Continuous g)
    (hk : DependsOn g (J ∪ U : Finset Site)) (hm : ∀ σ, (∫ ξ, g (fillRegion U σ ξ) ∂reference 2 U) ≤ 1) :
    (∫ σ, g σ / known ν J U σ ∂ν.toMeasure) ≤ 1 := by
  obtain ⟨s₀⟩ := nonempty_of_isProbabilityMeasure (sphereLaw 2)
  let σ₀ : Ω := fun _ => s₀
  let w := windowDensity 2 (J ∪ U) (betaChi,ν)
  let w₀ := windowDensity 2 J (betaChi,ν)
  let r : C(Pattern 2 (J ∪ U),Pattern 2 J) :=
    ⟨fun η x => η ⟨x.val,Finset.mem_union_left U x.property⟩,continuous_pi fun _ => continuous_apply _⟩
  have hw (η) : 0 < w η := windowDensity_pos _ _ _
  have hw₀ (η) : 0 < w₀ η := windowDensity_pos _ _ _
  let q : C(Pattern 2 (J ∪ U),ℝ) := ⟨fun η => g (fillRegion (J ∪ U) σ₀ η),hg.comp (continuous_fill _ _)⟩
  let G : C(Pattern 2 (J ∪ U),ℝ) := ⟨fun η => q η / (w η / w₀ (r η)),
    q.continuous.div (w.continuous.div (w₀.continuous.comp r.continuous) fun η => (hw₀ _).ne')
      fun η => (div_pos (hw η) (hw₀ _)).ne'⟩
  have he (σ : Ω) : g σ / known ν J U σ = observe G σ := by
    have h₁ : g σ = q (read (J ∪ U) σ) := hk fun x hx =>
      (show fillRegion (J ∪ U) σ₀ (read (J ∪ U) σ) x = σ x from dite_eq_left (show x ∈ J ∪ U from hx)).symm
    change g σ / _ = q (read (J ∪ U) σ) / _
    rw [h₁]
    rfl
  have hc : Continuous fun ζ : Pattern 2 J => w₀ ζ * ∫ ξ, g (fillRegion U (fillRegion J σ₀ ζ) ξ) ∂reference 2 U := by
    have h : Continuous fun p : Pattern 2 J × Pattern 2 U => g (fillRegion U (fillRegion J σ₀ p.1) p.2) :=
      hg.comp ((continuous_fillRegion U).comp (((continuous_fill J σ₀).comp continuous_fst).prodMk continuous_snd))
    have h' := continuous_parametric_integral_of_continuous (μ := reference 2 U)
      (f := fun ζ ξ => g (fillRegion U (fillRegion J σ₀ ζ) ξ)) h isCompact_univ
    rw [Measure.restrict_univ] at h'
    exact w₀.continuous.mul h'
  simp only [he]
  rw [integral_windowDensity (hν _ (Finset.Subset.refl _)).window G]
  have hq (η : Pattern 2 (J ∪ U)) : G η * w η = q η * w₀ (r η) := by
    change q η / (w η / w₀ (r η)) * w η = _
    have := (hw η).ne'
    have := (hw₀ (r η)).ne'
    field_simp
  change (∫ η, G η * w η ∂reference 2 (J ∪ U)) ≤ 1
  simp only [hq]
  let K (η : Pattern 2 (J ∪ U)) := q η * w₀ (r η)
  have hK : (∫ η, K η ∂reference 2 (J ∪ U)) = ∫ ζ, ∫ ξ, K (joinPattern hd ζ ξ) ∂reference 2 U ∂reference 2 J :=
    split_integral hd ((q.continuous.mul (w₀.continuous.comp r.continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _))
  refine hK.trans_le ?_
  have hj (ζ : Pattern 2 J) (ξ : Pattern 2 U) : K (joinPattern hd ζ ξ) =
      w₀ ζ * g (fillRegion U (fillRegion J σ₀ ζ) ξ) := by
    have h₁ : r (joinPattern hd ζ ξ) = ζ := funext fun x => join_left hd ζ ξ x.property _
    have h₂ : fillRegion (J ∪ U) σ₀ (joinPattern hd ζ ξ) = fillRegion U (fillRegion J σ₀ ζ) ξ := by
      funext x
      by_cases hu : x ∈ U
      · have hx := Finset.mem_union_right J hu
        simp only [fillRegion,dite_eq_left hx,dite_eq_left hu,join_right hd ζ ξ hu hx]
      · by_cases hx : x ∈ J
        · have hx' := Finset.mem_union_left U hx
          simp only [fillRegion,dite_eq_left hx',dite_eq_right hu,dite_eq_left hx,join_left hd ζ ξ hx hx']
        · have hx' : x ∉ J ∪ U := fun h => (Finset.mem_union.mp h).elim hx hu
          simp only [fillRegion,dite_eq_right hx',dite_eq_right hu,dite_eq_right hx]
    change g (fillRegion (J ∪ U) σ₀ (joinPattern hd ζ ξ)) * w₀ (r (joinPattern hd ζ ξ)) = _
    rw [h₁,h₂,mul_comm]
  simp only [hj,integral_const_mul]
  refine (integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (w₀.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) fun ζ =>
      mul_le_of_le_one_right (hw₀ ζ).le (hm _)).trans_eq ?_
  exact integral_windowDensity_one (hν J Finset.subset_union_left).window

/-- Known spins on the whole outer layer of a region determine the density inside. -/
theorem known_local (hν : InRegion betaChi (J ∪ N) ν) (hA : A ⊆ N) (hd : Disjoint J N)
    (hn : neighborhood N ⊆ J ∪ N) (σ : Ω) : known ν J A σ = cond N A σ := by
  have hj : ∀ x ∈ J, x ∉ N := fun x hx => Finset.disjoint_left.mp hd hx
  have h₁ : (J ∪ N) \ J = N := by ext x; grind
  have h₂ : (J ∪ N) \ (J ∪ A) = N \ A := by ext x; grind
  have f₁ := Scaling.Equator.Window.Ramp.Shell.factor hν (Finset.Subset.refl _)
    (Finset.subset_union_left : J ⊆ J ∪ N) (by rw [h₁]; exact hn) σ
  have f₂ := Scaling.Equator.Window.Ramp.Shell.factor hν (Finset.Subset.refl _)
    (Finset.union_subset_union (Finset.Subset.refl J) hA)
    (by rw [h₂]; exact (Ramp.neighbors Finset.sdiff_subset).trans hn) σ
  rw [h₁] at f₁
  rw [h₂] at f₂
  have h := f₁.symm.trans f₂
  have a₁ := density_pos (N \ A) σ
  have a₂ := positive ν J σ
  rw [known,cond,div_eq_div_iff a₂.ne' a₁.ne']
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
