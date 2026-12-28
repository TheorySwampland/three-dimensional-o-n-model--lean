module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Bound

/-! The centered Hilbert pairing of two traces is the sum of the
four physical diagonal components with the vacuum subtracted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open Stress.Insertion
open Stress.Insertion.Radial hiding step
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (plain traceAt pairAt vacuum shift)
open Stress.Fixed.Shell.Plane (radius_sub)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ e a : ℝ} {u v : Config 2 2}

open Dose.Neutral.Dipole (raw_inner)

def four (K : Kernel 2) (u v : Config 2 2) (i j : Fin 2) :=
  K 4 (Fin.append ![i,i] ![j,j]) (Fin.append u v)

def connected (K : Kernel 2) (Δ : ℝ) (u v : Config 2 2) :=
  (∑ i : Fin 2, ∑ j : Fin 2, four K u v i j) / 4 - chord Δ u * chord Δ v

def inverted (u : Config 2 2) := inversion ∘ u

theorem twice (u : Config 2 2) : inverted (inverted u) = u := by
  funext i
  exact inv_twice _

theorem cancel (Δ : ℝ) (hu : ∀ i, u i ≠ 0) :
    Pair.prefactor Δ u * Pair.prefactor Δ (inverted u) = 1 := by
  have hh : (∏ i, radius (inverted u i)^(2*Δ)) = (∏ i, radius (u i)^(2*Δ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [inverted,Function.comp_apply,inv_radius (hu i),Real.inv_rpow (radius_pos (hu i)).le]
  rw [Pair.prefactor,Pair.prefactor,hh,inv_inv,inv_mul_cancel₀]
  exact (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (radius_pos (hu i)) _).ne'

variable (h : Dose.Leg.Geometry K Δ)
include h

theorem single_inner (hu : Good u) (hv : Good v) (i j : Fin 2) :
    ⟪single K Δ u i,single K Δ v j⟫_ℝ =
      Pair.prefactor Δ u * four K (inverted u) v i j := by
  rw [single,single,state,dite_eq_left hu,state,dite_eq_left hv,raw_inner h]
  rfl

theorem vacuum_chord (hu : Good u) :
    chord Δ u = Pair.prefactor Δ u * chord Δ (inverted u) := by
  rw [← single_mean h hu 0,single,Pair.outside h _ hu]
  simp only [Pair.edge,Matrix.cons_val_zero,Matrix.cons_val_one,ite_true]
  rfl

theorem pairing (h₀ : Pair.UnitVacuum K Δ) (hu : Good u) (hv : Good v) :
    ⟪charge K Δ u,charge K Δ v⟫_ℝ = Pair.prefactor Δ u * connected K Δ (inverted u) v := by
  have hp (w : Config 2 2) : plain K Δ w = single K Δ w 0 + single K Δ w 1 := rfl
  have hv' (j : Fin 2) : ⟪vacuum K Δ,single K Δ v j⟫_ℝ = chord Δ v :=
    (real_inner_comm _ _).trans (single_mean h hv j)
  simp only [charge,hp,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,inner_add_left,inner_add_right,single_inner h hu hv,
    single_mean h hu,hv',show ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1 from h₀,
    connected,Fin.sum_univ_two,vacuum_chord h hu]
  ring

theorem read (h₀ : Pair.UnitVacuum K Δ) (hn : ∀ i, u i ≠ 0)
    (hu : Good (inverted u)) (hv : Good v) :
    connected K Δ u v = Pair.prefactor Δ u *
      ⟪charge K Δ (inverted u),charge K Δ v⟫_ℝ := by
  rw [pairing h h₀ hu hv,twice,← mul_assoc,cancel Δ hn,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
