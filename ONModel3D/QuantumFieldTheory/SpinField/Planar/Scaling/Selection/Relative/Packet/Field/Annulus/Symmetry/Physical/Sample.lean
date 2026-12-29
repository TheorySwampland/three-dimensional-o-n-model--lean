module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! Every distinct word uses the same realizing subsequence,
representatives and per-leg unit. Charged readings on this row
therefore have their component-normalized limits at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Critical.Interaction Collision NonGaussian Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Charge (reading)
open Stress.Fusion.Odd (shrink StationaryTerm)
open scoped RealInnerProductSpace Topology Classical

variable {ν : Collision.State} {K : Kernel 2} {Δ : ℝ}
    {A B P N : List (Point 2)} {m n : ℕ}

open Uniqueness.Rank.Radial.Wall.Read (gain)
open Stress.Fusion.Odd (append_comp grouped pair_scaled coeff)
open Stress.Fusion.Cartesian (group group_map)
open Stress.Fusion.Charge (site_expansion)

structure Sample (ν : Collision.State) (K : Kernel 2) where
  free : IsFreeBoundaryState betaChi ν
  unit : ℕ → Spacing
  site : ℕ → Point 2 → Site
  spin : ∀ {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n}, Function.Injective x →
    Tendsto (fun k => (unit k).val ^ n * spinMoment ν l (site k ∘ x)) atTop (𝓝 (K n l x))

theorem sample {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S f) (s : Field.Radial.System Q Δ) :
    Nonempty (Sample ν (normalizedKernel Q)) := by
  obtain ⟨a,ha,hl⟩ := hQ
  let z := probeUnit ν S f
  refine ⟨hν,fun k => ⟨gain Q * (z (a k)).val,mul_pos s.positive (z (a k)).property⟩,
    fun k => cell (a k),?_⟩
  intro n l x hx
  have ht : Tendsto (fun k => position (a k) ∘ (cell (a k) ∘ x)) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i =>
      (tendsto_rounded (x i)).comp (Ratio.tendsto_atBot_of_vanishing ha)
  refine ((Equator.Magnetic.tendsto hν hS hf ha hl l hx ht).const_mul (gain Q ^ n)).congr
    fun k => ?_
  rw [mul_pow,mul_assoc]

namespace Sample

variable (h : Sample ν K)

def entry (k : ℕ) (P N : List (Point 2)) : ℝ :=
  Cloud.site ν (fun _ => h.unit k) 0 (P.map (h.site k)) (N.map (h.site k))

theorem limit (hPN : (P ++ N).Nodup) :
    Tendsto (fun k => h.entry k P N) atTop (𝓝 (reading K 1 P N)) := by
  have hi : Function.Injective (Fin.append P.get N.get) := by
    rwa [← List.nodup_ofFn,List.ofFn_fin_append,List.ofFn_get,List.ofFn_get]
  simp only [entry,site_expansion,reading,one_pow,one_mul]
  exact tendsto_finsetSum _ fun l _ => (h.spin l hi).const_mul _

include h in
theorem reconstruct (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    {x : Config 2 n} {y : Config 2 m} (hi : Function.Injective (Fin.append y x))
    (t : (Fin n → Bool) → Bool) :
    K (m+n) (Fin.append k l) (Fin.append y x) =
      ∑ b, ∑ d, (coeff l b * coeff k d).re *
        reading K 1 (group x b (t b) ++ group y d (t b))
          (group x b (!(t b)) ++ group y d (!(t b))) := by
  have ht := tendsto_finsetSum Finset.univ fun b _ => tendsto_finsetSum Finset.univ fun d _ =>
    (h.limit (grouped hi b d (t b))).const_mul (coeff l b * coeff k d).re
  refine tendsto_nhds_unique (h.spin (Fin.append k l) hi) (ht.congr fun j => ?_)
  simp only [entry,append_comp,List.map_append]
  simpa only [group_map] using!
    (pair_scaled h.free (fun _ => h.unit j) 0 l k (h.site j ∘ x) (h.site j ∘ y) t).symm

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end
