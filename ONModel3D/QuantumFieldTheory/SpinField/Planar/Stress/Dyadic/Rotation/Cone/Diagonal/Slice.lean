module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Slice.Resolvent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Slice.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Slice.Stone
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Continuation of the diagonal Fourier series through the strip -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open Filter
open scoped Topology

namespace Continuation

variable {c : Table} {w z : ℂ} {x p : ℝ} {N : ℕ}

section Abel

variable (V : C(UnitInterval,ℂ) →L[ℂ] ℂ)

theorem kernel_evaluate (hw : ‖w‖ < 1) :
    (∑' n : ℕ, V (monomial n) * w^n) = V (kernel w) := by
  apply HasSum.tsum_eq
  refine (V.hasSum (kernel_series hw)).congr_fun fun n => ?_
  rw [map_smul,smul_eq_mul,mul_comm]

/-- Approach the boundary radially. The transfer value at the endpoint
one causes no pole at a real momentum strictly inside the slit. -/
theorem kernel_boundary (hx : (x:ℂ) ∈ Diamond.slit)
    (hs : Summable fun n : ℕ => V (monomial n)) :
    V (kernel (character x)) = ∑' n : ℕ, V (monomial n) * character x ^ n := by
  let r := fun t : ℝ => (t:ℂ) * character x
  let g := fun (t : ℝ) (n : ℕ) => V (monomial n) * r t ^ n
  have hr : Tendsto r (𝓝[<] 1) (𝓝 (character x)) := by
    have h : Continuous r := by unfold r; fun_prop
    have hr' := (h.tendsto (1:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
    simpa only [r,Complex.ofReal_one,one_mul] using hr'
  have ht (n) : Tendsto (g · n) (𝓝[<] 1) (𝓝 (V (monomial n) * character x ^ n)) :=
    (hr.pow n).const_mul _
  have hlt : ∀ᶠ t : ℝ in 𝓝[<] 1, ‖r t‖ < 1 := by
    have ha : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t :=
      (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    have hb : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
    filter_upwards [ha,hb] with t h₁ h₂
    unfold r
    rwa [norm_mul,character_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos h₁]
  have hb : ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ n, ‖g t n‖ ≤ ‖V (monomial n)‖ := by
    filter_upwards [hlt] with t ht n
    unfold g
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht.le)
  have hsum := tendsto_tsum_of_dominated_convergence (f := g) hs.norm ht hb
  have hk := (V.continuous.tendsto _).comp ((kernel_diff hx).continuousAt.tendsto.comp hr)
  exact tendsto_nhds_unique hk (hsum.congr' (hlt.mono fun t h => kernel_evaluate V h))

end Abel

variable {B : ℝ} {V : ℝ → C(UnitInterval,ℂ) →L[ℂ] ℂ}

theorem jointly_continuous (hV : ∀ p, ‖V p‖ ≤ B)
    (hm : ∀ n : ℕ, Continuous (fun p => V p (monomial n)))
    (g : ℂ → C(UnitInterval,ℂ)) (hg : ContinuousAt g z) (p : ℝ) :
    ContinuousAt (fun u : ℂ × ℝ => V u.2 (g u.1)) (z,p) := by
  have hv : ContinuousAt (fun u : ℂ × ℝ => V u.2 (g z)) (z,p) :=
    ((continuous_test hV hm (g z)).comp continuous_snd).continuousAt
  have hx : ContinuousAt (fun u : ℂ × ℝ => g u.1) (z,p) :=
    hg.comp' (x := (z,p)) (f := Prod.fst) continuous_fst.continuousAt
  have ht := ((tendsto_const_nhds (x := g z)).dist hx.tendsto).const_mul B
  change Tendsto (fun u : ℂ × ℝ => B * dist (g z) (g u.1)) (𝓝 (z,p))
    (𝓝 (B * dist (g z) (g z))) at ht
  rw [dist_self,mul_zero] at ht
  refine hv.tendsto.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun u => ?_) ht)
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  exact ((V u.2).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hV _) (norm_nonneg _))

def initial (c : Table) (N : ℕ) (z : ℂ) (p : ℝ) : ℂ :=
  ∑ i ∈ Finset.range N, coefficient c i p * character z ^ i

def right (c : Table) (N : ℕ) (V : ℝ → C(UnitInterval,ℂ) →L[ℂ] ℂ) (z : ℂ) (p : ℝ) : ℂ :=
  initial c N z p + character z ^ N * V p (kernel (character z))

theorem right_continuous (hs : Summable (Function.uncurry c)) (hV : ∀ p, ‖V p‖ ≤ B)
    (hm : ∀ n : ℕ, Continuous (fun p => V p (monomial n))) (N : ℕ) :
    ContinuousOn (Function.uncurry (right c N V)) (Diamond.slit ×ˢ Set.univ) := by
  have hχ : Continuous (fun u : ℂ × ℝ => character u.1) :=
    character_diff.continuous.comp continuous_fst
  have hi : Continuous (Function.uncurry (initial c N)) :=
    continuous_finsetSum (Finset.range N) fun i _ =>
      ((coefficient_continuous hs i).comp continuous_snd).mul (hχ.pow i)
  have hj : ContinuousOn (fun u : ℂ × ℝ => V u.2 (kernel (character u.1)))
      (Diamond.slit ×ˢ Set.univ) := by
    rintro ⟨z,p⟩ ⟨hz,_⟩
    exact (jointly_continuous hV hm _ (kernel_character hz).continuousAt p).continuousWithinAt
  exact hi.continuousOn.add ((hχ.pow N).continuousOn.mul hj)

theorem right_diff (c : Table) (N : ℕ) (V : ℝ → C(UnitInterval,ℂ) →L[ℂ] ℂ) (p : ℝ) :
    DifferentiableOn ℂ (fun z => right c N V z p) Diamond.slit := by
  intro z hz
  have hi : DifferentiableAt ℂ (fun z => initial c N z p) z := by
    unfold initial character
    fun_prop
  have hk := (V p).differentiableAt.comp (f := fun t => kernel (character t))
    z (kernel_character hz)
  exact (hi.add (((character_diff z).pow N).mul hk)).differentiableWithinAt

theorem right_trace (hs : Summable (Function.uncurry c))
    (hm : ∀ n : ℕ, ∀ p, coefficient c ((N:ℤ)+n) p = V p (monomial n))
    (hx : (x:ℂ) ∈ Diamond.slit) (p : ℝ) :
    right c N V x p = piece c x p := by
  have hu : Summable fun n : ℕ => V p (monomial n) := by
    have hN : Function.Injective (fun i : ℕ => (N:ℤ) + i) := by
      intro i j he
      change (N:ℤ) + i = (N:ℤ) + j at he
      omega
    exact ((coefficient_summable hs p).comp_injective hN).congr fun n => hm n p
  rw [right,initial,kernel_boundary _ hx hu,← tsum_mul_left,piece,
    ← (piece_summable hs x p).sum_add_tsum_nat_add N]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (tsum_congr fun i => ?_)
  · rw [wave_nat]
  · rw [wave_nat,pow_add,show ((i+N:ℕ):ℤ) = (N:ℤ)+i by omega,hm]
    ring

theorem one_side (hs : Summable (Function.uncurry c)) (ht : Tail c) : Diamond.Slice (piece c) := by
  obtain ⟨N,B,V,hV,hm⟩ := ht
  change ∀ n : ℕ, ∀ p, coefficient c ((N:ℤ)+n) p = V p (monomial n) at hm
  have hc (i : ℕ) : Continuous fun p => V p (monomial i) :=
    (coefficient_continuous hs ((N:ℤ)+i)).congr (hm i)
  exact ⟨right c N V,right_continuous hs hV hc N,right_diff _ _ _,
    fun _ hx => right_trace hs hm hx⟩

def reverse (z : ℂ) := ((2*Real.pi:ℝ):ℂ) - z

theorem reverse_mem (hz : z ∈ Diamond.slit) : reverse z ∈ Diamond.slit := by
  change 0 < (reverse z).re ∧ (reverse z).re < 2 * Real.pi
  rw [reverse,Complex.sub_re,Complex.ofReal_re]
  exact ⟨sub_pos.mpr hz.2,sub_lt_self _ hz.1⟩

end Continuation

open Continuation

/-- A finite middle part and the two positive transfer tails extend to
one common slit, continuously in the transverse momentum. -/
theorem slice {c : Table} (hs : Summable (Function.uncurry c))
    (hp : Tail c) (hn : Tail (fun n j => c (-n) j)) : Diamond.Slice (fourier c) := by
  obtain ⟨F,hF,hd,he⟩ := one_side hs hp
  obtain ⟨G,hG,hg,ht⟩ := one_side (flip_summable hs) hn
  refine ⟨fun z p => F z p + G (reverse z) p - Continuation.coefficient c 0 p,?_,?_,?_⟩
  · have hq : Continuous (fun u : ℂ × ℝ => (reverse u.1,u.2)) := by unfold reverse; fun_prop
    have hm : Set.MapsTo (fun u : ℂ × ℝ => (reverse u.1,u.2))
        (Diamond.slit ×ˢ Set.univ) (Diamond.slit ×ˢ Set.univ) :=
      fun _ hu => ⟨reverse_mem hu.1,Set.mem_univ _⟩
    exact (hF.add (hG.comp hq.continuousOn hm)).sub
      (((coefficient_continuous hs 0).comp continuous_snd).continuousOn)
  · intro p
    have hr : Differentiable ℂ reverse := by unfold reverse; fun_prop
    exact ((hd p).add ((hg p).comp hr.differentiableOn (fun _ h => reverse_mem h))).sub
      (differentiableOn_const _)
  · intro q hq p
    have hr : reverse q = ((2*Real.pi-q:ℝ):ℂ) := (Complex.ofReal_sub _ _).symm
    have hm := reverse_mem hq
    rw [hr] at hm
    change F q p + G (reverse q) p - Continuation.coefficient c 0 p = fourier c q p
    rw [he q hq p,hr,ht _ hm p,Continuation.split hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
