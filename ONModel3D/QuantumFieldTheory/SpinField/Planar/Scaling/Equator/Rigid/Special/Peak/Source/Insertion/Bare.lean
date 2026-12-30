module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Definition
import Mathlib.Tactic.Ring

/-! At zero source the two physical holes and their contact
counterterms disappear identically. The resulting sampled
coefficient is the one that controls the divergence mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Stress.Fixed Peak Peak.Wall Peak.Curvature
open Stress.Fixed.Construction.Mesh
open StatisticalMechanics
open Equator.Quiet.Profile.Primitive (Family Control)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero shift_smul)

theorem field_zero (F : Frame) : F.field 0 = 0 := by
  funext σ
  simp [Frame.field]

theorem mean_zero (F : Frame) (X : Observable) :
    F.mean 0 X = ∫ σ, X σ ∂F.ν.toMeasure := by
  simp [Frame.mean, Gap.Pressure.tilted, Frame.weight, field_zero]

theorem insert_zero (F : Frame) (u : ℝ) (z : Site) (ω : Point 2 → ℝ) :
    F.insert u z 0 ω = shift z F.A := by
  have he : F.removed u z 0 = 0 := by funext x; simp [Frame.removed]
  funext σ
  simp [Frame.insert, he, field_zero]

theorem pair_zero (F : Frame) (h : (∫ σ, F.A σ ∂F.ν.toMeasure) = 0)
    (u v : ℝ) (z : Site) (ω : Point 2 → ℝ) :
    F.pair u v z 0 ω = ∫ σ, F.A σ * shift z F.A σ ∂F.ν.toMeasure := by
  simp only [Frame.pair, Frame.one, mean_zero, insert_zero, shift_zero, Pi.mul_apply,
    h, zero_mul, sub_zero]

theorem response_zero (F : Frame) (u v : ℝ) (z : Site) (ω b : Point 2 → ℝ) :
    F.response u v z 0 ω b = 0 := by
  have he (g : Point 2 → ℝ) : F.source 0 g = 0 := by funext x; simp [Frame.source]
  simp only [Frame.response, he, Frame.pair, Frame.one, insert_zero]
  exact deriv_const ..

theorem axial_zero (F : Frame) (h : (∫ σ, F.A σ ∂F.ν.toMeasure) = 0)
    (u v a : ℝ) (q : ℕ) (ω : Point 2 → ℝ) :
    F.pair u v (Pi.single 2 (2 * (q : ℤ))) 0 ω / a ^ 2 =
      axialProduct F.ν (a⁻¹ • F.A) q := by
  rw [pair_zero F h, axialProduct, shift_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm a⁻¹ _ a⁻¹,
    integral_const_mul, ← sq, inv_pow]
  rw [inv_mul_eq_div]

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ U t : ℝ} {E : Correction Y F O m b t₀} {x : ℕ → Sample}
    {ν : Grid.Law} {V : ℝ → Fin 3 → Observable} {A : ℝ → ℝ → ℝ → Observable}
    {g : Control} {l : Ultrafilter ℕ} {q : ℕ → ℕ}

theorem axial_limit
    (h : Family g ν Y O' V b t₀ E.β τ A) (hO : O ⊆ O')
    (hx : ∀ n, Sample.Valid E (x n)) (hd : Tendsto (Sample.depth ∘ x) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ x) atTop (𝓝 0)) (hl : (l : Filter ℕ) ≤ atTop)
    (hU : AxialLaw l ν (fun n => terminal (x n).j) (stepReading E x (atVisit A x)) U)
    {G : ℕ → Frame} (hν : ∀ n, (G n).ν = ν) (hA : ∀ n, (G n).A = atVisit A x n)
    (u v : ℕ → ℝ) (ω : ℕ → Point 2 → ℝ) (ht : 0 < t)
    (hq : Tendsto (fun n => (q n : ℝ) / terminal (x n).j) l (𝓝 t)) :
    Tendsto (fun n => (G n).pair (u n) (v n) (Pi.single 2 (2 * (q n : ℤ))) 0 (ω n) /
      Sample.size E (x n) ^ 2) l (𝓝 (U ^ 2 / (2 * t) ^ 6)) := by
  refine (hU _ ht _ hq).congr' ?_
  filter_upwards [(visit_primitive h hO hx hd hv).filter_mono hl,
    ((tendsto_atStep hx hd).eventually_ge_atTop 0).filter_mono hl] with n hi hm
  have he : (∫ σ, (G n).A σ ∂(G n).ν.toMeasure) = 0 := by
    rw [hν, hA]
    exact (hi.at_one g.rate.le hm).1.mean_zero
  rw [axial_zero _ he, hν, hA, stepReading]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
