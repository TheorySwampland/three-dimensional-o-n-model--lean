module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian.Integral

/-!
# Exact Cartesian reconstruction at one mesh

The sum over charge assignments is the same for the single magnetic
point and for the contracted three-point insertion. Each term carries
the same number of powers of the magnetic unit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian

open Critical Critical.Interaction Scaling.Collision NonGaussian Filter
open QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Ring (spinUnit)
open NonGaussian.Harmonic.Spatial (point index)
open Fusion.Charge (mode mode_eq continuous_mode reading Channel representative_limit)
open scoped Topology ComplexConjugate


variable {I : Type} {n : ℕ} {ν : State}

def combine (i : Fin 2) (l : Fin n → Fin 2) (x : Fin n → I)
    (F : List I → List I → ℝ) : ℝ :=
  ∑ t, ∑ b, (weight i l t b).re * F (group x b t) (group x b (!t))

def central (F : List I → List I → ℝ) (p : I) (P N : List I) : ℝ :=
  F (p :: P) N

def contracted (F : List I → List I → ℝ) (p u v : I) (P N : List I) : ℝ :=
  (F (p :: u :: P) (v :: N) + F (p :: v :: P) (u :: N)) / 2

def charged (ν : State) (P N : List Site) := (siteMoment ν P N).re

theorem single_identity (hν : IsFreeBoundaryState betaChi ν) (i : Fin 2)
    (l : Fin n → Fin 2) (p : Site) (x : Fin n → Site) :
    spinMoment (N := 2) ν (Fin.cons i l) (Fin.cons p x) =
      combine i l x (central (charged ν) p) := by
  have he := integral_expand ν i l p x (M := fun _ => 1) continuous_const
    (E := fun t b => charged ν (p :: group x b t) (group x b (!t)))
    (fun t b => by simpa only [Complex.ofReal_one, one_mul, charged] using product_integral hν t b p x)
  simpa only [spinMoment, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul,
    spinProduct, combine, central] using! he

theorem pair_identity (hν : IsFreeBoundaryState betaChi ν) (i : Fin 2)
    (l : Fin n → Fin 2) (p : Site) (x : Fin n → Site) (u v : Site) :
    (∑ a : Fin 2, spinMoment (N := 2) ν (Fin.cons a (Fin.cons a (Fin.cons i l)))
      (Fin.cons u (Fin.cons v (Fin.cons p x)))) =
      combine i l x (contracted (charged ν) p u v) := by
  let H (a : Fin 2) (σ : SpinConfiguration 2) :=
    (σ u).val a * (σ v).val a * spinProduct i l p x σ
  have hh (a : Fin 2) : Integrable (H a) ν.toMeasure := by
    have hcont (j : Fin 2) (y : Site) : Continuous (fun σ : SpinConfiguration 2 => (σ y).val j) :=
      (EuclideanSpace.proj j).continuous.comp (continuous_spin 2 y)
    have hsp : Continuous (spinProduct i l p x) :=
      (hcont i p).mul (continuous_spinProduct (N := 2) l x)
    exact (((hcont a u).mul (hcont a v)).mul hsp).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he := integral_expand ν i l p x (continuous_pairing u v)
    (E := fun t b => contracted (charged ν) p u v (group x b t) (group x b (!t)))
    (fun t b => pair_integral hν t b p x u v)
  have hr (σ : SpinConfiguration 2) : pairing (σ u) (σ v) * spinProduct i l p x σ =
      ∑ a : Fin 2, H a σ := by rw [pairing, Finset.sum_mul]
  simp_rw [hr] at he
  rw [integral_finsetSum _ (fun a _ => hh a)] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, H, spinProduct, mul_assoc]
  rfl

theorem single_scaled (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (k : ℕ)
    (i : Fin 2) (l : Fin n → Fin 2) (p : Site) (x : Fin n → Site) :
    spinUnit z k ^ (n + 1) * spinMoment (N := 2) ν (Fin.cons i l) (Fin.cons p x) =
      combine i l x (central (Cloud.site ν z k) p) := by
  rw [single_identity hν]
  simp only [combine, central, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Cloud.site, List.length_cons, Nat.add_right_comm, length_group, mul_left_comm]
  rfl

theorem pair_scaled (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (k : ℕ)
    (i : Fin 2) (l : Fin n → Fin 2) (p : Site) (x : Fin n → Site) (u v : Site) :
    spinUnit z k ^ (n + 3) *
      (∑ a : Fin 2, spinMoment (N := 2) ν (Fin.cons a (Fin.cons a (Fin.cons i l)))
        (Fin.cons u (Fin.cons v (Fin.cons p x)))) =
      combine i l x (contracted (Cloud.site ν z k) p u v) := by
  rw [pair_identity hν]
  simp only [combine, contracted, charged, Finset.mul_sum, Cloud.site, List.length_cons]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
  have hsize : (group x b t).length + 1 + 1 + ((group x b (!t)).length + 1) = n + 3 := by
    have := length_group x b t
    omega
  rw [hsize]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian
end
