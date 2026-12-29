module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Ordered.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Factorial.Table
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Wick.Spaced
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Interior.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Taylor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Factorial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Rigidity
import Mathlib.Tactic.Linarith

/-! Ordered Euclidean word bounds give Gevrey growth on the same reconstruction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Critical.Interaction Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open Equator.Magnetic (kernel)
open Projection Projection.Entire.Energy.Insertion
open Thermal.Crossing.Coulomb (Chart)
open ConformalFieldTheory.Ward (ordered_slice)
open scoped Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {Δ C : ℝ}

private theorem spaced_bound
    (hb : ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n) (h : ℝ),
      0 < h → (∀ i j, i < j → ((j.val - i.val : ℕ) : ℝ) * h ≤ x j 0 - x i 0) →
      |kernel Q n l x| ≤ (C * h ^ (-Δ)) ^ n)
    (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n) (h : ℝ) (hh : 0 < h)
    (hx : ∀ i j, i ≠ j → h ≤ |x i 0 - x j 0|) :
    |kernel Q n l x| ≤ (C * h ^ (-Δ)) ^ n := by
  let t : Fin n → ℝ := fun i => x i 0
  have hi : Function.Injective t := by
    intro i j he
    by_contra hij
    have hp := hx i j hij
    change x i 0 = x j 0 at he
    rw [he,sub_self,abs_zero] at hp
    exact hh.not_ge hp
  let π := Tuple.sort t
  have hg := ordered_gap (t ∘ π) h (Tuple.monotone_sort t) fun i j hij =>
    hx (π i) (π j) (π.injective.ne hij)
  rw [← kernel_permute (Q := Q) l (x := x) (fun _ _ he => hi (congrFun he 0)) π]
  exact hb n (l ∘ π) (x ∘ π) h hh hg

private theorem tube_bound_near (hm : Reconstructs Q M W) (hc : Chart (kernel Q)) (hC : 0 < C)
    (hb : ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n) (h : ℝ),
      0 < h → h ≤ 1 → (∀ i j, i ≠ j → h ≤ |x i 0 - x j 0|) → |kernel Q n l x| ≤ (C * h ^ (-Δ)) ^ n) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n : ℕ, 0 < n → ∀ l : Fin n → Fin 2,
      ∃ F : ComplexConfig 2 n → ℂ, DifferentiableOn ℂ F (forwardTube 2 n) ∧
        HasBoundaryValue F (W n l) ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Config 2 n,
          ‖F (approach x (steps n) t)‖ ≤ A^n * t^(-(Δ*n)) := by
  let A := max 1 (C * (2:ℝ)^Δ)
  refine ⟨A,le_max_left _ _,?_⟩
  rintro (_|k) hn l
  · exact (lt_irrefl 0 hn).elim
  obtain ⟨F,hf,_,hlim,hF⟩ := hm.2.2.1 _ l
  have hs := ordered_slice (l := l) (intrinsic hm).1 hf (fun f => (hF f).2)
  refine ⟨F,hf,hlim,fun t ht ht₁ x => ?_⟩
  let R := C * (t/2)^(-Δ)
  have hR : 0 < R := mul_pos hC (Real.rpow_pos_of_pos (half_pos ht) _)
  have hR' : R ≤ A * t^(-Δ) := by
    unfold R
    rw [Real.div_rpow ht.le zero_le_two,div_eq_mul_inv,
      ← Real.rpow_neg zero_le_two,neg_neg,mul_comm (t^(-Δ)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)
  have h := Ordered.read hc ht hR (fun n l x => hb n l x _ (half_pos ht)
    (by linarith only [ht₁])) l hf hs x
  refine h.trans ((pow_le_pow_left₀ hR.le hR' _).trans_eq ?_)
  rw [mul_pow,← Real.rpow_mul_natCast ht.le,neg_mul]

/-- The short-distance Wick bound suffices for Gevrey growth at the real boundary. -/
theorem growth_of_wick_near (hm : Reconstructs Q M W) (hc : Chart (kernel Q)) (hhi : Δ < 3/4)
    (hb : ∃ C > (0:ℝ), ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n) (h : ℝ),
      0 < h → h ≤ 1 → (∀ i j, i ≠ j → h ≤ |x i 0 - x j 0|) →
      |kernel Q n l x| ≤ (C * h ^ (-Δ)) ^ n) :
    Entire.Growth W (Gevrey.windows (5/4)) := by
  obtain ⟨C,hC,hb⟩ := hb
  obtain ⟨A,hA,hF⟩ := tube_bound_near hm hc hC hb
  refine growth_of_bound hm ?_
  intro B hB
  obtain ⟨D,hD,hbound⟩ := factorial_bound hA hB hhi
  refine ⟨D,hD,?_⟩
  intro n hn l f hf hb g hg
  obtain ⟨F,hd,hl,hK⟩ := hF n hn l
  let k := ⌈(3:ℝ)*n/4⌉₊
  have hkn : (3:ℝ)*n/4 ≤ k := Nat.le_ceil _
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hak : Δ*n < k := by linarith only [hkn,mul_lt_mul_of_pos_right hhi hn']
  let G (x : Config 2 n) := ∏ i, f i (x i)
  obtain ⟨h₁,h₂⟩ := Interior.real_test f hf
  have hy := Ordered.forward n
  have hlim : Tendsto (Interior.reading F (steps n) G 0) (𝓝[>] 0) (𝓝 (W n l g)) := by
    refine (hl g _ hy).congr fun t => ?_
    simp only [Interior.reading,pow_zero,one_mul,jet,hg,G]
  refine (edge_bound_near (M := budget A B n) hk hak ?_ ?_ hlim).trans (hbound n hn)
  · exact fun j _ _ ht => Interior.reading_deriv hd hy h₁ h₂ j ht
  exact fun j _ t ht ht₁ => Interior.reading_bound hA hB ht f hf hb (hK t ht ht₁) j

/-- A uniform Euclidean bound supplies the same Gevrey window growth for all component words. -/
theorem growth_of_wick_bound (hm : Reconstructs Q M W) (hc : Chart (kernel Q)) (hhi : Δ < 3/4)
    (hb : ∃ C > (0:ℝ), ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n) (h : ℝ),
      0 < h → (∀ i j, i < j → ((j.val - i.val : ℕ) : ℝ) * h ≤ x j 0 - x i 0) →
      |kernel Q n l x| ≤ (C * h ^ (-Δ)) ^ n) :
    Entire.Growth W (Gevrey.windows (5/4)) := by
  obtain ⟨C,hC,hb⟩ := hb
  exact growth_of_wick_near hm hc hhi ⟨C,hC,fun n l x h hh _ => spaced_bound hb n l x h hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
