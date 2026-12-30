module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Exist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Rule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A letter function in the middle of a block is seen by one new letter
only. For fixed spins the new letters of all other blocks are independent
of it, and only a private change of the letter at the origin remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory ProbabilityTheory Reference
open Critical Stress.Fixed Meet
open Recovery.Layer.Band.Tree (one combine child)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℓ M ρ r : ℕ}

/-- The letters of one block. -/
def block (M : ℕ) (i : Site) (w : Site → A) : Word A M := fun e => w (child M i e)

/-- The letters of a block which the rule reads. -/
def zone (M ρ : ℕ) (i : Site) : Finset Site := (box (M-ρ)).image fun e => width M • i+e

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem zone_depends {T : Site → Word A M → Law A} (hT : Central M ρ T) (i : Site) (a : A) :
    DependsOn (fun w => (T i (block M i w)).mass a) (zone M ρ i : Set Site) := by
  intro w w' h
  refine congrArg (fun L : Law A => L.mass a) (hT i _ _ fun x hx => ?_)
  exact h _ (Finset.mem_coe.mpr (mem_image_of_mem _ hx))

theorem mem_zone {x i : Site} : x ∈ zone M ρ i ↔ ∀ k, |x k-(width M:ℤ)*i k| ≤ ((M-ρ:ℕ):ℤ) := by
  have h (y : Site) : y ∈ box (M-ρ) ↔ ∀ k, |y k| ≤ ((M-ρ:ℕ):ℤ) := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
    simp only [abs_le]
  constructor
  · intro hx k
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simpa [nsmul_eq_mul] using (h y).mp hy k
  · intro hx
    refine mem_image.mpr ⟨x-width M • i,(h _).mpr fun k => ?_,by abel⟩
    simpa [nsmul_eq_mul] using hx k

private theorem far {i j : ℤ} (h : i ≠ j) : (width M:ℤ) ≤ |(width M:ℤ)*i-(width M:ℤ)*j| := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  exact le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.one_le_abs (sub_ne_zero.mpr h))

private theorem width_cast : (width M:ℤ) = 2*M+1 := by
  unfold width
  push_cast
  ring

theorem zone_disjoint {i j : Site} (h : i ≠ j) : Disjoint (zone M ρ i) (zone M ρ j) := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  have h₁ := mem_zone.mp hx k
  have h₂ := mem_zone.mp hx' k
  have h₃ := far (M := M) hk
  have h₄ : |(width M:ℤ)*i k-(width M:ℤ)*j k| ≤ |x k-(width M:ℤ)*i k|+|x k-(width M:ℤ)*j k| := by
    have := abs_sub (x k-(width M:ℤ)*j k) (x k-(width M:ℤ)*i k)
    rw [show x k-(width M:ℤ)*j k-(x k-(width M:ℤ)*i k) = (width M:ℤ)*i k-(width M:ℤ)*j k by ring] at this
    linarith
  have h₅ : ((M-ρ:ℕ):ℤ) ≤ M := by exact_mod_cast Nat.sub_le _ _
  rw [width_cast] at h₃ h₄
  rw [width_cast] at h₁ h₂
  linarith

/-- The region read by a shifted letter function. -/
def patch (r : ℕ) (d : Site) : Finset Site := (box r).image fun e => d+e

theorem patch_disjoint (hr : r ≤ ρ) (hρ : ρ ≤ M) {d i : Site} (hd : d ∈ box M) (hi : i ≠ 0) :
    Disjoint (patch r d) (zone M ρ i) := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hi
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have h₁ := mem_zone.mp hx' k
  have h₂ : |d k| ≤ (M:ℤ) := abs_le.mpr
    ((StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff d M).mp hd k)
  have h₃ : |y k| ≤ (r:ℤ) := abs_le.mpr
    ((StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff y r).mp hy k)
  have h₄ := far (M := M) (show i k ≠ 0 from hk)
  rw [mul_zero,sub_zero,width_cast] at h₄
  rw [width_cast,Pi.add_apply,Nat.cast_sub hρ] at h₁
  have h₅ : |(2*(M:ℤ)+1)*i k| ≤ |d k+y k-(2*(M:ℤ)+1)*i k|+(|d k|+|y k|) := by
    have := abs_sub (d k+y k) (d k+y k-(2*(M:ℤ)+1)*i k)
    rw [sub_sub_cancel] at this
    linarith [abs_add_le (d k) (y k)]
  have h₆ : (r:ℤ) ≤ ρ := by exact_mod_cast hr
  linarith

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem patch_depends {F : (Site → A) → ℝ} (hF : DependsOn F (box r : Set Site)) (d : Site) :
    DependsOn (fun w => F (Reference.shift d w)) (patch r d : Set Site) := fun _ _ h =>
  hF fun i hi => h (d+i) (Finset.mem_coe.mpr (mem_image_of_mem _ hi))

variable (U : Sensor Ω A) (σ : Ω)

/-- The covariance of a shifted function and the new letter at the origin. -/
def covariance (T : Site → Word A M → Law A) (F : (Site → A) → ℝ) (d : Site) (a : A) : ℝ :=
  ∫ w, F (Reference.shift d w)*(T 0 (block M 0 w)).mass a ∂U.given σ-
    (∫ w, F (Reference.shift d w) ∂U.given σ)*∫ w, (T 0 (block M 0 w)).mass a ∂U.given σ

/-- One shifted function together with all new letters in a box. -/
theorem block_split (hr : r ≤ ρ) (hρ : ρ ≤ M) {T : Site → Word A M → Law A} (hT : Central M ρ T)
    {F : (Site → A) → ℝ} (hF : DependsOn F (box r : Set Site)) {d : Site} (hd : d ∈ box M)
    {S : Finset Site} (h₀ : 0 ∈ S) (v : Site → A) :
    ∫ w, F (Reference.shift d w)*∏ i ∈ S, (T i (block M i w)).mass (v i) ∂U.given σ =
      ((∫ w, F (Reference.shift d w) ∂U.given σ)*(∫ w, (T 0 (block M 0 w)).mass (v 0) ∂U.given σ)+
        covariance U σ T F d (v 0))*∏ i ∈ S.erase 0, ∫ w, (T i (block M i w)).mass (v i) ∂U.given σ := by
  have hz (i : Site) : DependsOn (fun w => (T i (block M i w)).mass (v i)) (zone M ρ i : Set Site) :=
    zone_depends hT i (v i)
  obtain ⟨h₁,h₂⟩ := zone_prod U σ (S.erase 0) (V := zone M ρ)
    (f := fun i w => (T i (block M i w)).mass (v i))
    (fun i _ j _ h => zone_disjoint h) fun i _ => hz i
  have hdis : Disjoint (patch r d ∪ zone M ρ 0) ((S.erase 0).biUnion (zone M ρ)) := by
    refine (disjoint_biUnion_right _ _ _).mpr fun i hi => disjoint_union_left.mpr ⟨?_,?_⟩
    · exact patch_disjoint hr hρ hd (mem_erase.mp hi).1
    · exact zone_disjoint (mem_erase.mp hi).1.symm
  have h₃ : DependsOn (fun w => F (Reference.shift d w)*(T 0 (block M 0 w)).mass (v 0))
      ((patch r d ∪ zone M ρ 0 : Finset Site) : Set Site) := fun w w' h => congrArg₂ (·*·)
    (patch_depends hF d fun i hi => h i (Finset.mem_coe.mpr (mem_union_left _ (Finset.mem_coe.mp hi))))
    (hz 0 fun i hi => h i (Finset.mem_coe.mpr (mem_union_right _ (Finset.mem_coe.mp hi))))
  have h₄ := zone_mul U σ hdis h₃ h₁
  rw [h₂] at h₄
  unfold covariance
  rw [add_sub_cancel,← h₄]
  refine integral_congr_ae (.of_forall fun w => ?_)
  change F (Reference.shift d w)*∏ i ∈ S, (T i (block M i w)).mass (v i) = _
  rw [← mul_prod_erase S _ h₀]
  exact (mul_assoc _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
