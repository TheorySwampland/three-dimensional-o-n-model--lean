module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Approximation

/-! Simultaneous approximation at each fixed radius. The
lattice error is measured on the actual source and the limiting error
in the radial norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Uniqueness.Rank.Radial.Projection (Separates project project_pair)
open scoped Topology InnerProductSpace

open Stress.Insertion.Radial hiding Band
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {F : Type} [AddCommGroup F] [Module ℝ F]
    {f : F →ₗ[ℝ] Space G Δ} {R : ℕ → ℕ → F →ₗ[ℝ] ℝ}
    {x y : Space G Δ} {m n : ℕ → ℕ → ℝ}

def Lift (f : F →ₗ[ℝ] Space G Δ) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ)
    (m : ℕ → ℕ → ℝ) (x : Space G Δ) : Prop :=
  ∀ j, ∀ ε > (0:ℝ), ∃ A, ‖f A-x‖ < ε ∧ ∀ᶠ i in atTop, |R j i A-m j i| < ε

namespace Lift

theorem test (f : F →ₗ[ℝ] Space G Δ) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ) (A : F) :
    Lift f R (fun j i => R j i A) (f A) := by
  intro j ε he
  exact ⟨A,by simpa using he,Eventually.of_forall fun _ => by simpa using he⟩

theorem zero (f : F →ₗ[ℝ] Space G Δ) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ) : Lift f R (fun _ _ => 0) 0 := by
  simpa only [map_zero] using test f R 0

theorem add (hm : Lift f R m x) (hn : Lift f R n y) :
    Lift f R (fun j i => m j i+n j i) (x+y) := by
  intro j ε he
  obtain ⟨A,ha,ha'⟩ := hm j _ (half_pos he)
  obtain ⟨B,hb,hb'⟩ := hn j _ (half_pos he)
  refine ⟨A+B,?_,?_⟩
  · rw [map_add,add_sub_add_comm]
    exact (norm_add_le ..).trans_lt ((add_lt_add ha hb).trans_eq (add_halves ε))
  filter_upwards [ha',hb'] with i hi hj
  rw [map_add,add_sub_add_comm]
  exact (abs_add_le ..).trans_lt ((add_lt_add hi hj).trans_eq (add_halves ε))

theorem smul (hm : Lift f R m x) (a : ℝ) :
    Lift f R (fun j i => a*m j i) (a • x) := by
  intro j ε he
  let δ := ε/(|a|+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hb : |a| * δ < ε := (mul_lt_mul_of_pos_right (lt_add_one _) hd).trans_eq
    (mul_div_cancel₀ _ (by positivity))
  obtain ⟨A,ha,ha'⟩ := hm j δ hd
  refine ⟨a • A,?_,?_⟩
  · rw [map_smul,← smul_sub,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ha.le (abs_nonneg _)).trans_lt hb
  filter_upwards [ha'] with i hi
  rw [map_smul,smul_eq_mul,← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left hi.le (abs_nonneg _)).trans_lt hb

theorem closed {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → Space G Δ} {a : ι → ℕ → ℕ → ℝ} (hu : Tendsto u l (𝓝 x))
    (ha : ∀ᶠ k in l, Lift f R (a k) (u k))
    (hm : ∀ j ε, 0 < ε → ∀ᶠ k in l, ∀ᶠ i in atTop, |a k j i-m j i| < ε) :
    Lift f R m x := by
  intro j ε he
  obtain ⟨k,hk,hx,hb⟩ := (ha.and ((Metric.tendsto_nhds.mp hu _ (half_pos he)).and
    (hm j _ (half_pos he)))).exists
  obtain ⟨A,hA,ha'⟩ := hk j _ (half_pos he)
  rw [dist_eq_norm] at hx
  refine ⟨A,(norm_sub_le_norm_sub_add_norm_sub _ (u k) _).trans_lt
    ((add_lt_add hA hx).trans_eq (add_halves ε)),?_⟩
  filter_upwards [ha',hb] with i hi hj
  exact (abs_sub_le _ (a k j i) _).trans_lt ((add_lt_add hi hj).trans_eq (add_halves ε))

theorem admissible (h : Lift f R m x) (hm : ∀ j, ∀ᶠ i in atTop, 0 ≤ m j i) :
    Admissible f R x := by
  intro j ε he
  obtain ⟨A,hA,ha⟩ := h j ε he
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,hm j] with i hi hj
  exact (abs_lt.mp hi).1.le.trans (sub_le_self _ hj)

theorem approximates (h : Lift f R m x) :
    Approximates f R (m 0) (fun y => ⟪y,x⟫_ℝ) := by
  intro ε he
  obtain ⟨A,hA,ha⟩ := h 0 ε he
  refine ⟨A,fun y => ?_,ha.mono fun i hi => (abs_sub_comm ..).le.trans hi.le⟩
  rw [← inner_sub_right,mul_comm ε]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left hA.le (norm_nonneg _))

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion
end
