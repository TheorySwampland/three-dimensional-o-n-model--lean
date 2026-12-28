module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Limit

/-!
# Compatibility of moments at two different tensor centers

The weak divergence holds exactly in the natural center of each
tensor. Comparing against continuous annular weights moves the second
identity to the first center, and then moves its moments back.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Multiple.Expansion.Window.Table (ringRegion ring_compact ringRegion_neg)
open Grading (Action)
open Tier.Ward (Velocity)
open Stress.Collision
open Tower.Charge (Isolates Adjoins charge Empty)
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ κ : Fin 3 × Fin 3 → ι} {b : ι} {ρ : E → ι} {F : Fin 3 → Fin 3 → E}
    {r t : ℝ} {g : RealTest} {u : Point 2}

namespace Close

variable {D G : ℕ → Diagram}

theorem integrated (h : Close D G) (hD : ∀ᶠ n in atTop, Testable (D n))
    (hG : ∀ᶠ n in atTop, Testable (G n)) (α : Fin 3 → Point 2 → ℝ)
    (hα : ∀ i, Continuous (α i)) (hs : ∀ i, tsupport (α i) ⊆ ringRegion) (j k l : Fin 3) :
    Small atTop (fun n => (∫ x, ∑ i, D n i j k l x * α i x) -
      ∫ x, ∑ i, G n i j k l x * α i x) := by
  have hi (i : Fin 3) := h.weighted hD hG (hα i) (hs i) i j k l
  unfold Stress.Collision.Small at hi
  have hu := tendsto_finsetSum Finset.univ (fun i _ => hi i)
  rw [Finset.sum_const_zero] at hu
  refine hu.congr' ?_
  filter_upwards [hD,hG] with n hd hg
  rw [Finset.sum_sub_distrib,integral_finsetSum _ (fun i _ => hd i j k l _ (hα i) (hs i)),
    integral_finsetSum _ (fun i _ => hg i j k l _ (hα i) (hs i))]

theorem weak (h : Close D G) (hD : ∀ᶠ n in atTop, Testable (D n))
    (hG : ∀ᶠ n in atTop, Testable (G n)) (hg : Weak atTop G) :
    Weak atTop D := by
  intro f hf j k l
  have hd := h.integrated hD hG (fun i => ⇑(wardPartial ℝ i f))
    (fun i => (wardPartial ℝ i f).continuous)
    (fun i => (Multiple.Expansion.Window.partial_support f i).trans hf) j k l
  exact (hd.add (hg f hf j k l)).congr fun _ => sub_add_cancel _ _

theorem moments (h : Close D G) (hD : ∀ᶠ n in atTop, Testable (D n))
    (hG : ∀ᶠ n in atTop, Testable (G n))
    (hcut : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion) (a j k l : Fin 3) :
    Small atTop (fun n => moment (D n) g a j k l - moment (G n) g a j k l) :=
  h.integrated hD hG (fun i x => x a * wardPartial ℝ i g x)
    (fun i => (continuous_apply a).mul (wardPartial ℝ i g).continuous)
    (fun i => (tsupport_mul_subset_right (f := fun x : Point 2 => x a)
      (g := ⇑(wardPartial ℝ i g))).trans (hcut i)) j k l

theorem balance (h : Close (fun n => exchange (D n)) G)
    (hD : ∀ᶠ n in atTop, Testable (D n)) (hG : ∀ᶠ n in atTop, Testable (G n))
    (hd : Weak atTop D) (hg : Weak atTop G)
    (hcut : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion) (a j b l : Fin 3) :
    Small atTop (fun n =>
      moment (D n) g a j b l + moment (D n) g b j a l -
        (moment (G n) g a l b j + moment (G n) g b l a j)) := by
  have hE := hD.mono fun _ h => h.exchange
  have he := h.weak hE hG hg
  have hm := (he.quadratic_sum hcut a b l j).sub (hd.quadratic_sum hcut a b j l)
  have h₁ := h.moments hE hG hcut a l b j
  have h₂ := h.moments hE hG hcut b l a j
  have ht := (hm.add h₁).add h₂
  unfold Stress.Collision.Small at ht
  refine ht.congr' ?_
  filter_upwards [hD] with n hh
  rw [moment_eq hh hcut]
  ring

end Close

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
