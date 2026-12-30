module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Grown
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Prior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Rescale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tame
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The change of the cell width of the averaged reading. The moments of
the error grow at a known rate, so they are bounded in the free box of
the large cell as well. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset MeasureTheory StatisticalMechanics NonGaussian
open Pinned (Grows)
open Recovery.Layer.Band (Tree.combine Tree.grid)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

private theorem rescale_rate {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {n : ℕ}
    (hx : ∀ (e : Fin 3 → Bool) (s S : ℕ) (o a b t : Site), 2 ≤ s → S ≤ (4*n+2)*s → (∀ j, a j ≤ b j) →
      Beyond e (node s o a) (node s o fun j => b j + 1) t s S →
      Tame ν.toMeasure C fun σ => ∑ u ∈ cells a b, corner s e (node s o u) σ -
        wedge e (node s o a) (node s o fun j => b j + 1) t σ) {m : ℕ} (hm : 1 ≤ m) :
    Tame ν.toMeasure C fun σ => reading (Tree.combine n m) σ - smooth n m σ := by
  let s := 2*m+1
  let M := Tree.combine n m
  have hM : 2*M+1 = (2*n+1)*s := by
    simp only [M,s,Tree.combine,width]
    ring
  have hM' : ((2*M+1 : ℕ):ℤ) = (2*n+1)*s := by exact_mod_cast hM
  let c := (64 * ((box M).card:ℝ)^3)⁻¹
  let a (j : Split n m) : Site := fun i => shifts j i - n
  let b (j : Split n m) : Site := fun i => shifts j i + n
  have hsum (j : Split n m) (f : Site → ℝ) : ∑ u ∈ cells (a j) (b j), f u =
      ∑ d : ↥(box n), f (shifts j + d.val) := by
    rw [sum_coe_sort (box n) fun d => f (shifts j + d)]
    refine sum_nbij' (fun u => u - shifts j) (fun d => shifts j + d) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      refine (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => ?_
      have := mem_cells.mp hu i
      simp only [a,b] at this
      rw [Pi.sub_apply]
      omega
    · intro d hd
      refine mem_cells.mpr fun i => ?_
      have := (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp hd i
      simp only [a,b,Pi.add_apply]
      omega
    · exact fun u _ => add_sub_cancel _ _
    · exact fun d _ => add_sub_cancel_left _ _
    · exact fun u _ => congrArg f (add_sub_cancel _ _).symm
  have ht (j : Split n m) : Tame ν.toMeasure C fun σ =>
      corner (2*M+1) j.1 (node s (base (small j)) (a j)) σ -
        ∑ d : ↥(box n), corner s j.1 (node s (base (small j)) (shifts j + d.val)) σ := by
    let l := node s (base (small j)) (a j)
    have hr : (fun i => l i + (2*M+1 : ℕ)) = node s (base (small j)) fun i => b j i + 1 := by
      funext i
      simp only [l,node,a,b]
      rw [hM']
      ring
    have h₁ := hx j.1 s ((4*n+2)*s) (base (small j)) (a j) (b j) (reach (2*M+1) j.1 l) (by omega)
      le_rfl (fun i => by simp only [a,b]; omega) fun i => by
        have h₂ := congrFun hr i
        have h₃ : (0:ℤ) ≤ n*s := by positivity
        have h₄ : (0:ℤ) ≤ s := Int.natCast_nonneg s
        change l i ≤ _ ∧ _
        rw [← h₂,hM']
        refine ⟨by linarith only [h₃,h₄],?_⟩
        change if j.1 i then l i + (2*n+1)*(s:ℤ) + s ≤ reach (2*M+1) j.1 l i ∧
          reach (2*M+1) j.1 l i - l i ≤ _ else reach (2*M+1) j.1 l i + s ≤ l i ∧
            l i + (2*n+1)*(s:ℤ) - reach (2*M+1) j.1 l i ≤ _
        simp only [reach,hM']
        push_cast
        split_ifs <;> constructor <;> linarith only [h₃,h₄]
    have h₂ := h₁.mul (-1)
    simp only [abs_neg,abs_one,one_mul] at h₂
    convert h₂ using 2 with σ
    rw [hsum j fun u => corner s j.1 (node s (base (small j)) u) σ,corner_wedge,hr]
    ring
  have hw : ∑ _j : Split n m, |c| ≤ 1 := by
    have h₁ := blend_weight M
    have hcard : Fintype.card (Split n m) = Fintype.card (Choice M) := by
      have h := Fintype.card_congr (Tree.grid n m)
      simp only [Fintype.card_prod] at h ⊢
      rw [h]
    rw [sum_const,card_univ] at h₁ ⊢
    rw [hcard]
    exact h₁.le
  have hs := Tame.sum univ hC hw fun j _ => ht j
  simp only [one_mul,mul_sub,sum_sub_distrib] at hs
  convert hs using 2 with σ
  rw [large_reading,smooth_split]

/-- The moments of the error grow at most like a power of k to the k. -/
theorem rescale_grows (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : ∃ B : ℕ, 1 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
    Grows ν B fun σ => reading (Tree.combine n m) σ - smooth n m σ := by
  obtain ⟨B,hB,h₁⟩ := across_rate hν (4*n+2+2)
  have hr (k : ℕ) : 0 ≤ rate B k := by unfold rate; positivity
  let c : ℕ := (4*n+2)^3*24
  refine ⟨B+c,by omega,fun m hm k hk => ?_⟩
  have h₂ := rescale_rate (n := n) (C := fun k => ((4*n+2 : ℕ):ℝ)^3*(8*rate B k+8*rate B k+8*rate B k))
    (fun k => by have := hr k; positivity) (block_rate (fun k => by have := hr k; positivity)
      (beyond_rate hr h₁)) hm
  refine (h₂.moment hk).trans ?_
  have h₃ : ((4*n+2 : ℕ):ℝ)^3*(8*rate B k+8*rate B k+8*rate B k) = c*rate B k := by
    simp only [c]
    push_cast
    ring
  rw [h₃,pow_mul]
  refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg c) (hr k)) ?_ k
  have hc : 1 ≤ c := Nat.succ_le_of_lt (by positivity)
  have h₄ : (c:ℝ) ≤ (((B+c)*k : ℕ):ℝ)^c := by
    have h₅ : c ≤ (B+c)*k := by nlinarith only [hk,hc]
    exact (Nat.cast_le.mpr h₅).trans (le_self_pow₀ (by exact_mod_cast hc.trans h₅) (by omega))
  have h₆ : rate B k ≤ (((B+c)*k : ℕ):ℝ)^B :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.mul_le_mul_right k (Nat.le_add_right B c))) B
  rw [pow_add,mul_comm]
  exact mul_le_mul h₆ h₄ (Nat.cast_nonneg c) (by positivity)

theorem supported_smooth (n m : ℕ) : Supported (5*(2*Tree.combine n m+1)) (smooth n m) := by
  refine Supported.sum univ fun i _ => ?_
  obtain ⟨B,hB⟩ := (supported_reading m).bounded
  have h : Supported (5*(2*Tree.combine n m+1)) fun σ =>
      reading m (StatisticalMechanics.shift (node (2*m+1) 0 (place i)) σ) := by
    refine ⟨(supported_reading m).measurable.comp (continuous_shift _).measurable,⟨B,fun σ => hB _⟩,
      fun σ τ hx => (supported_reading m).depends fun x hh => hx _ ?_⟩
    refine (box_mem_iff _ _).mpr fun j => ?_
    have h₁ := (box_mem_iff _ _).mp hh j
    have h₂ := (box_mem_iff _ _).mp i.1.property j
    have h₃ := (box_mem_iff _ _).mp i.2.1.property j
    have h₄ := (box_mem_iff _ _).mp i.2.2.1.property j
    have h₅ := (box_mem_iff _ _).mp i.2.2.2.property j
    have hp : -(4*(n:ℤ)) ≤ place i j ∧ place i j ≤ 4*n := by
      simp only [place,Pi.add_apply]
      constructor <;> omega
    have hM : ((Tree.combine n m : ℕ):ℤ) = n*(2*m+1)+m := by
      simp only [Tree.combine,width]
      push_cast
      ring
    have hs : (0:ℤ) ≤ 2*m+1 := by positivity
    have h₆ := mul_le_mul_of_nonneg_left hp.1 hs
    have h₇ := mul_le_mul_of_nonneg_left hp.2 hs
    have h₈ : (0:ℤ) ≤ (n:ℤ)*(2*m+1) := by positivity
    change _ ≤ (0:ℤ) + ((2*m+1 : ℕ):ℤ)*place i j + x j ∧ (0:ℤ) + ((2*m+1 : ℕ):ℤ)*place i j + x j ≤ _
    push_cast at h₁ ⊢
    rw [hM]
    constructor <;> nlinarith only [h₁.1,h₁.2,h₆,h₇,h₈]
  exact h.mul _

/-- The error of the change of the cell width in the free box of the large cell. -/
theorem free_rescale (hν : IsFreeBoundaryState betaChi ν) (n k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    (∫ σ, |reading (Tree.combine n m) σ - smooth n m σ|^k
      ∂(freeCube (32*(2*Tree.combine n m+1))).toMeasure) ≤ C := by
  obtain ⟨B,hB,h⟩ := rescale_grows hν n
  obtain ⟨C,hC,hf⟩ := Pinned.free_moment hν hB k
  refine ⟨C,hC,?_⟩
  have ht : Tendsto (fun m => 32*(2*Tree.combine n m+1)) atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) tendsto_id
    simp only [Tree.combine,id]
    omega
  filter_upwards [ht.eventually hf,eventually_ge_atTop 1] with m hm hm'
  have hs := ((supported_reading (Tree.combine n m)).sub (supported_smooth n m)).mono
    (Nat.mul_le_mul_right (2*Tree.combine n m+1) (show 5 ≤ 32 by norm_num))
  exact hm _ ⟨hs.measurable,hs.bounded⟩ hs.depends (h m hm')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
