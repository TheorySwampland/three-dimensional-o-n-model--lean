module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Cubic

/-! The analytic table inherits permutations of all legs, common
translations and every cubic symmetry. These identities use the
original lattice law along the same ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Peak.Wall (terminal tendsto_terminal)
open Gap.Compact (representatives)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {X : ℕ → Observable} {m : ℕ} {z : Config 2 m}

def sites (t : ℕ → ℝ) (j : ℕ) := Stencil.site (mesh (terminal (t j)))

theorem sites_limit (ht : Tendsto t u atTop) (z : Config 2 m) :
    Tendsto (fun i => Stress.position (mesh (terminal (t i))) ∘ (sites t i ∘ z)) u (𝓝 z) :=
  (representatives mesh_vanishing z).comp (tendsto_terminal.comp ht)

theorem placed (ht : Tendsto t u atTop) (x : Point 2) :
    Tendsto (fun i => Stress.position (mesh (terminal (t i))) (sites t i x)) u (𝓝 x) :=
  tendsto_pi_nhds.mp (sites_limit (m := 1) ht (fun _ => x)) 0

namespace Table

variable (A : Table u ν t X) (ht : Tendsto t u atTop)

include ht

theorem permute (v : Fin m → Symbol) (hz : Function.Injective z) (p : Equiv.Perm (Fin m)) :
    A.H m (v ∘ p) (z ∘ p) = A.H m v z := by
  refine tendsto_nhds_unique ((A.read _).moving (hz.comp p.injective) (sites_limit ht _))
    (((A.read v).moving hz (sites_limit ht _)).congr fun i => ?_)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact (Equiv.prod_comp p (fun j => slot ν (t i) (X i) (v j)
    (moveSpin (sites t i (z j)) σ))).symm

variable (hν : IsFreeBoundaryState betaChi ν) (hx : Scalar u t X)

include hν hx

theorem translate (v : Fin m → Symbol) (hz : Function.Injective z) (x : Point 2) :
    A.H m v (fun j => x + z j) = A.H m v z := by
  let w (i : ℕ) (j : Fin m) := sites t i x + sites t i (z j)
  have hw : Tendsto (fun i => Stress.position (mesh (terminal (t i))) ∘ w i) u
      (𝓝 (fun j => x + z j)) := by
    refine tendsto_pi_nhds.mpr fun j => ((placed ht x).add (placed ht (z j))).congr fun i => ?_
    funext k
    simp [w, Stress.position, mul_add]
  have h₁ : Function.Injective (fun j => x + z j) := fun _ _ he => hz (add_left_cancel he)
  refine tendsto_nhds_unique ((A.read v).moving (x := w) h₁ hw)
    (((A.read v).moving hz (sites_limit ht _)).congr' ?_)
  filter_upwards [hx.bounded] with i hi
  exact (product_translate hν (X := slots ν t X v i) (fun j => slot_bounded hi _)
    (sites t i x) (sites t i ∘ z)).symm

theorem cubic (v : Fin m → Symbol) (hz : Function.Injective z)
    (p : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) :
    A.H m v (cube p b ∘ z) = A.H m v z := by
  let w (i : ℕ) := lattice p b ∘ sites t i ∘ z
  have hw : Tendsto (fun i => Stress.position (mesh (terminal (t i))) ∘ w i) u
      (𝓝 (cube p b ∘ z)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    refine (((cube_continuous p b).tendsto _).comp (placed ht (z j))).congr fun i => ?_
    exact (lattice_at p b _ _).symm
  refine tendsto_nhds_unique ((A.read v).moving (x := w) ((cube_injective p b).comp hz) hw)
    (((A.read v).moving hz (sites_limit ht _)).congr' ?_)
  filter_upwards [hx.bounded, hx.symmetry] with i hi hi'
  exact (product_cubic hν (t := t i) hi hi' v p b (sites t i ∘ z)).symm

end Table


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
