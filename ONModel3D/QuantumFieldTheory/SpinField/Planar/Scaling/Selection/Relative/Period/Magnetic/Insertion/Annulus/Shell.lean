module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Vector
import Mathlib.Tactic.Linarith

/-! Scalar convergence of shell readings with a fixed principal part is stable under linear combinations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak

open MeasureTheory Module Finset Filter
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open Network.Flow.Joint.Density.Annulus (Total total total_spec)
open QFTInfra.Foundation (radius)
open Stress.Geometry (continuous_radius radius_smul)
open scoped Topology Classical

variable {J E : Type} [CommRing J] [Algebra ℝ J] [CommRing E] [Algebra ℝ E]
    {f g : Vector → J} {w v : J} {s t : Set Vector}

structure Regular (S : ℕ → Set Vector) (f : Vector → J) (v : J) : Prop where
  exists_integral : ∀ j, Total (S j) f (total (S j) f)
  series : ∀ μ : Dual ℝ J, Summable fun j => μ (total (S j) f - v)

namespace Regular

variable {S : ℕ → Set Vector}

theorem left (hf : Regular S f v) (c : J) : Regular S (fun z => c*f z) (c*v) := by
  have ht j := Weak.left (hf.exists_integral j) c
  refine ⟨fun j => by rw [(ht j).eq]; exact ht j,fun μ => ?_⟩
  refine (hf.series (μ.comp (LinearMap.mulLeft ℝ c))).congr fun j => ?_
  change μ (c * (_ - _)) = _
  rw [(ht j).eq,mul_sub]

theorem add (hf : Regular S f v) (hg : Regular S g w) :
    Regular S (fun z => f z + g z) (v+w) := by
  have ht j := Weak.add (hf.exists_integral j) (hg.exists_integral j)
  refine ⟨fun j => by rw [(ht j).eq]; exact ht j,fun μ => ?_⟩
  refine ((hf.series μ).add (hg.series μ)).congr fun j => ?_
  rw [(ht j).eq,← map_add,add_sub_add_comm]

theorem sub (hf : Regular S f v) (hg : Regular S g w) :
    Regular S (fun z => f z - g z) (v-w) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.left (-1))

theorem sum {ι : Type} (a : Finset ι) {F : ι → Vector → J} {v : ι → J}
    (h : ∀ i ∈ a, Regular S (F i) (v i)) :
    Regular S (fun z => ∑ i ∈ a, F i z) (∑ i ∈ a, v i) := by
  have ht j := Weak.sum a (fun i hi => (h i hi).exists_integral j)
  refine ⟨fun j => by rw [(ht j).eq]; exact ht j,fun μ => ?_⟩
  refine (summable_sum (s := a) (fun i hi => (h i hi).series μ)).congr fun j => ?_
  rw [(ht j).eq,← sum_sub_distrib,map_sum]

theorem congr (hf : Regular S f v) (hs : ∀ j, MeasurableSet (S j))
    (he : ∀ j, ∀ z ∈ S j, f z = g z) (hv : v = w) : Regular S g w := by
  subst w
  have ht j := Weak.congr (hf.exists_integral j) (hs j) (he j)
  refine ⟨fun j => by rw [(ht j).eq]; exact ht j,fun μ => ?_⟩
  exact (hf.series μ).congr fun j => by rw [(ht j).eq]

end Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak
end
