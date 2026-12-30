module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The norm of a sandwich is at most a fixed multiple of the first absolute
prediction of its reading at the wall of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Stiffness.Markov (lower upper level)
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate.Door
open Recovery.Plane.Sheet.Mirror.Time (Bounded observe project project_inner project_test readLp
  readLp_inner)
open Equator.Loop.Time.Light.Plane (Whole atom atom_ae atom_dense)
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row hit area agree area_plane observed_hit)
open scoped Topology ComplexInnerProductSpace ComplexConjugate

variable {F : Observable} {a b s : ℕ}

theorem prediction_flip (F : Observable) (n : ℕ) : prediction (flip F) n = prediction F n := by
  have h := Stress.Fixed.prediction_signedPermutation F n (Equiv.refl _) (fun i => decide (i ≠ 0))
  rw [← h]
  congr 1
  funext σ
  refine congrArg F (funext fun u => congrArg σ (funext fun i => ?_))
  fin_cases i <;> simp [axisReflection,signedPermutation,Stress.direction]

/-- The reading of the chain with index i. -/
def part (F : Observable) (i : ℕ) : Observable := piece (flip F) F i

theorem flip_depends (hd : DependsOn F (box s : Set Site)) :
    DependsOn (flip F) (box s : Set Site) := by
  intro σ τ he
  refine hd fun u hu => he _ ?_
  have h := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hu
  refine (PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => ?_
  have hi := h i
  fin_cases i
  · simp only [Fin.zero_eta,axisReflection,Function.update_self]
    simp only [Fin.zero_eta] at hi
    omega
  · simpa [axisReflection] using hi
  · simpa [axisReflection] using hi

theorem part_prediction (F : Observable) (i n : ℕ) : prediction (part F i) n = prediction F n := by
  unfold part piece
  split
  · exact prediction_flip F n
  · rfl

theorem place_height (ha : 16*s ≤ a) (hb : 16*s ≤ b) (i : ℕ) : 16*s ≤ place a b i := by
  unfold place
  split <;> omega

theorem place_gap (ha : 16*s ≤ a) (hb : 16*s ≤ b) {i j : ℕ} (hij : i < j) :
    place a b i + 32*s ≤ place a b j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hij
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · unfold place
    rcases Nat.even_or_odd i with he | he
    · have ho : ¬ Even (i+0+1) := by rw [add_zero,Nat.even_add_one]; exact not_not.mpr he
      rw [ite_eq_left he,ite_eq_right ho]
      nlinarith
    · have ho : Even (i+0+1) := by rw [add_zero,Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr he
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr he),ite_eq_left ho]
      nlinarith
  · have h₁ : place a b i ≤ i*(a+b) + (a+b) := by unfold place; split <;> omega
    have h₂ : (i+k+1)*(a+b) ≤ place a b (i+k+1) := Nat.le_add_right _ _
    have h₃ : (i+2)*(a+b) ≤ (i+k+1)*(a+b) := Nat.mul_le_mul_right _ (by omega)
    have h₄ : (i+2)*(a+b) = i*(a+b) + (a+b) + (a+b) := by ring
    omega

theorem place_end (ha : 16*s ≤ a) (hb : 16*s ≤ b) {i k : ℕ} (hi : i < 2*k) :
    place a b i + 16*s ≤ 2*k*(a+b) := by
  have h₁ : place a b i + 16*s ≤ i*(a+b) + (a+b) := by unfold place; split <;> omega
  have h₂ : (i+1)*(a+b) ≤ 2*k*(a+b) := Nat.mul_le_mul_right _ hi
  have h₃ : (i+1)*(a+b) = i*(a+b) + (a+b) := by ring
  omega

theorem height_le_norm (u : Site) : |(u 0 : ℝ)| ≤ ‖u‖ := by
  have h := norm_le_pi_norm u 0
  rwa [Int.norm_eq_abs] at h

/-- The chain between two copies of one function of the plane. -/
theorem chain_bound {ν : ProbabilityMeasure Config} {C : ℝ}
    (hC : ∀ (L : Type) [Fintype L] (s : ℕ), 1 ≤ s →
      ∀ (x : L → Site) (Z : L → Observable) (H : Observable) (K : ℝ),
        (Pairwise fun i j => 32 * (s : ℝ) ≤ ‖x i - x j‖) →
        (∀ i, Continuous (Z i)) → (∀ i, DependsOn (Z i) (box s : Set Site)) →
        (∀ i, Far s (x i) H) → Continuous H → (∀ σ, |H σ| ≤ K) →
        |∫ σ, (∏ i, Z i (shift (x i) σ)) * H σ ∂ν.toMeasure| ≤ K * ∏ i, C * prediction (Z i) s)
    (hs : 1 ≤ s) (ha : 16*s ≤ a) (hb : 16*s ≤ b) (hF : Continuous F)
    (hd : DependsOn F (box s : Set Site)) {A : Finset Site} (hA : (A : Set Site) ⊆ level 0 0)
    {v : Observable} (hv : Continuous v) (hvd : DependsOn v (A : Set Site)) {R : ℝ}
    (hR : ∀ σ, |v σ| ≤ R) (k : ℕ) :
    |∫ σ, (∏ i ∈ Finset.range (2*k), part F i (shift (lift (place a b i)) σ)) *
      (v σ * v (shift (lift (2*k*(a+b))) σ)) ∂ν.toMeasure| ≤ R^2 * ((C * prediction F s)^2)^k := by
  have hcont (i : ℕ) : Continuous (part F i) := by
    unfold part piece
    split
    · exact hF.comp (Scaling.Collision.Replica.Reflect.continuous_flip 0 0)
    · exact hF
  have hdep (i : ℕ) : DependsOn (part F i) (box s : Set Site) := by
    unfold part piece
    split
    · exact flip_depends hd
    · exact hd
  have hsep : Pairwise fun i j : Fin (2*k) =>
      32 * (s : ℝ) ≤ ‖lift (place a b i) - lift (place a b j)‖ := by
    have key (i j : Fin (2*k)) (hij : i < j) :
        32 * (s : ℝ) ≤ ‖lift (place a b i) - lift (place a b j)‖ := by
      refine le_trans ?_ (height_le_norm _)
      have h := place_gap ha hb (show (i:ℕ) < j from hij)
      have h' : (place a b i : ℝ) + 32*s ≤ place a b j := by exact_mod_cast h
      simp only [lift,Pi.sub_apply,Pi.single_eq_same,Int.cast_sub,Int.cast_natCast]
      rw [abs_sub_comm]
      exact le_trans (by linarith only [h']) (le_abs_self _)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · rw [norm_sub_rev]
      exact key j i h
  have hfar (i : Fin (2*k)) : Far s (lift (place a b i))
      fun σ => v σ * v (shift (lift (2*k*(a+b))) σ) := by
    refine Far.mul ⟨hv,A,hvd,fun u hu => ?_⟩
      ⟨hv.comp (continuous_shift _),A.image (fun u => lift (2*k*(a+b)) + u),?_,?_⟩
    · refine le_trans ?_ (height_le_norm _)
      have h₀ : u 0 = 0 := hA hu
      have h := place_height ha hb i
      have h' : 16*(s:ℝ) ≤ place a b i := by exact_mod_cast h
      simp only [lift,Pi.sub_apply,Pi.single_eq_same,h₀,zero_sub,Int.cast_neg,Int.cast_natCast,abs_neg]
      refine le_trans ?_ (le_abs_self _)
      linarith only [h',Nat.cast_nonneg (α := ℝ) s]
    · intro σ τ he
      exact hvd fun u hu => he _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩)
    · intro w hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
      refine le_trans ?_ (height_le_norm _)
      have h₀ : u 0 = 0 := hA hu
      have h := place_end ha hb i.isLt
      have h' : (place a b i : ℝ) + 16*s ≤ ((2*k*(a+b):ℕ):ℝ) := by exact_mod_cast h
      simp only [lift,Pi.sub_apply,Pi.add_apply,Pi.single_eq_same,h₀,add_zero,Int.cast_sub,
        Int.cast_natCast]
      refine le_trans ?_ (le_abs_self _)
      linarith only [h',Nat.cast_nonneg (α := ℝ) s]
  have hR₀ : 0 ≤ R := (abs_nonneg _).trans (hR (Stress.Fixed.exterior 0))
  have h := hC (Fin (2*k)) s hs (fun i => lift (place a b i)) (fun i => part F i)
    (fun σ => v σ * v (shift (lift (2*k*(a+b))) σ)) (R^2) hsep (fun i => hcont i) (fun i => hdep i)
    hfar (hv.mul (hv.comp (continuous_shift _))) fun σ => by
      rw [abs_mul,sq]
      exact mul_le_mul (hR _) (hR _) (abs_nonneg _) hR₀
  simp only [part_prediction,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  rw [← pow_mul]
  refine le_of_eq_of_le (congrArg _ (integral_congr_ae (.of_forall fun σ => ?_))) h
  exact congrArg (· * _) (Finset.prod_range fun i => part F i (shift (lift (place a b i)) σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
