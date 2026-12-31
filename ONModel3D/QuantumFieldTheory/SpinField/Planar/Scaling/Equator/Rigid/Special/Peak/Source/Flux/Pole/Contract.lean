module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
import Mathlib.Tactic.Ring

/-! Contract a matrix of local observations into one vector.
The pairing formula uses the relabelled entries of the matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open QFTInfra.Foundation Critical NonGaussian Filter MeasureTheory
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_finsetSum_le prediction_smul)
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Stress.Fixed.Gap (pairing)
open WallFilter.Average (act)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}
    {Z : Fin 3 → Fin 3 → Observable} {u : Ultrafilter ℕ} {q : ℕ → ℕ} {P L : ℝ}

def contract (w : Fin 3 → Fin 3 → ℝ) (Z : Fin 3 → Fin 3 → Observable) :=
  ∑ i, ∑ j, w i j • Z i j

theorem contract_price {W : Fin 3 → Fin 3 → ℕ → Observable} {w : Fin 3 → Fin 3 → ℝ}
    (hw : ∀ i j, |w i j| ≤ L) (hp : 0 ≤ P) (h : ∀ i j, Priced ↑u q (W i j) P) :
    Priced ↑u q (fun n => contract w (fun i j => W i j n)) (9*L*P) := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with n hn
  have hb (i j) := (hn i j).1.smul (w i j)
  have hr (i) := IsBoundedObservable.finsetSum _ (hb i) Finset.univ
  refine ⟨IsBoundedObservable.finsetSum _ hr _,?_,?_⟩
  · intro σ τ he
    simp only [contract,Finset.sum_apply,Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (w i j • ·) ((hn i j).2.1 he)
  refine (prediction_finsetSum_le _ _ hr _).trans ?_
  refine le_trans (b := ∑ _ : Fin 3, ∑ _ : Fin 3, L*P) (Finset.sum_le_sum fun i _ =>
    (prediction_finsetSum_le _ _ (hb i) _).trans (Finset.sum_le_sum fun j _ => ?_)) ?_
  · rw [prediction_smul]
    exact (mul_le_mul_of_nonneg_left (hn i j).2.2 (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hw i j) hp)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem contract_pair (ρ : CubeAction) (w : Fin 3 → Fin 3 → ℝ)
    (hx : IsBoundedObservable X) (hs : WallFilter.Scalar X) (hy : IsBoundedObservable Y)
    (hz : ∀ i j, IsBoundedObservable (Z i j)) :
    pairing ν (act ρ (contract w (fun i j => X * Z i j))) Y =
      ∑ i, ∑ j, w (ρ.1 i) (ρ.1 j) * pairing ν (act ρ (Z (ρ.1 i) (ρ.1 j))) (X * Y) := by
  have h (i j) := ((hz i j).reindex (Stress.Fixed.Construction.Mesh.Grid.Cube.sites ρ.1 ρ.2)).mul (hx.mul hy)
  let F := fun i j => fun σ => w i j * (act ρ (Z i j) σ * (X * Y) σ)
  have hi (i j) : Integrable (F i j) ν.toMeasure := ((h i j).integrable ν).const_mul _
  have he : pairing ν (act ρ (contract w (fun i j => X * Z i j))) Y =
      ∫ σ, ∑ i, ∑ j, F i j σ ∂ν.toMeasure := by
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [F,act,contract,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
      hs.cubic,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he,integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j,
    ← Equiv.sum_comp ρ.1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi _ j,← Equiv.sum_comp ρ.1]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
