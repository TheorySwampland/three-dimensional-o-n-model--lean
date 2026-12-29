module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Square

/-! Passing through a fixed finite probability table preserves
the simultaneous approximation. This lets us take limits of
the full variation, including the absolute values. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Approx

open MeasureTheory Filter Critical Scaling Layer.Match
open UniqueCFT.Report (Law)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {l : Filter ℕ} {D : ℕ → ℕ}
    {F G : ℕ → Ω → ℝ} {X Y : Field 2 → ℝ}

theorem sub (h : Approx ν S l D F X) (g : Approx ν S l D G Y) :
    Approx ν S l D (fun k σ => F k σ - G k σ) (fun ω => X ω - Y ω) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (g.mul (-1))

theorem absolute (h : Approx ν S l D F X) :
    Approx ν S l D (fun k σ => |F k σ|) (fun ω => |X ω|) := by
  obtain ⟨B,hB⟩ := h.bounded
  refine ⟨h.continuous.abs,⟨B,fun ω => (abs_abs _).le.trans (hB ω)⟩,
    fun k => (h.source k).abs,fun k => (h.realized k).abs,?_⟩
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) h.error
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (h.integrable_error k)
    (.of_forall fun σ => ?_)
  exact (sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub _ _))

variable {I A : Type} [Fintype I] [Fintype A] {T : (I → ℝ) → Law A} {C : ℝ}

theorem mass (hT : Draw.Stable T C) {U : ℕ → Ω → I → ℝ} {V : Field 2 → I → ℝ}
    (h : ∀ i, Approx ν S l D (fun k σ => U k σ i) (fun ω => V ω i)) (a : A) :
    Approx ν S l D (fun k σ => (T (U k σ)).mass a) (fun ω => (T (V ω)).mass a) := by
  refine ⟨(hT.continuous a).comp (continuous_pi fun i => (h i).continuous),
    ⟨1,fun ω => (abs_of_pos ((T (V ω)).positive a)).le.trans ((T (V ω)).le_one a)⟩,
    fun k => (hT.continuous a).comp (continuous_pi fun i => (h i).source k),
    fun k => (hT.continuous a).comp (continuous_pi fun i => (h i).realized k),?_⟩
  have ht := (tendsto_finsetSum Finset.univ fun i _ => (h i).error).const_mul (C^2)
  rw [Finset.sum_const_zero,mul_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) ht
  have hi (i : I) (_ : i ∈ Finset.univ) := (h i).integrable_error k
  rw [← integral_finsetSum _ hi,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_finsetSum _ hi).const_mul _) (.of_forall fun σ => ?_)
  let x := U k σ
  let y := V (Sphere.sample ν S (D k) σ)
  have he := (Finset.single_le_sum (f := fun b => |(T x).mass b - (T y).mass b|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans (hT.bound x y)
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow,norm_sub_rev] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hp : 0 ≤ ∑ i, (x i - y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) hp).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  apply (Real.le_sqrt (norm_nonneg _) hp).mpr
  rw [Pi.sub_apply,Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun j => (x j - y j)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem variation {P Q : ℕ → Ω → Law A} {U V : Field 2 → Law A}
    (h : ∀ a, Approx ν S l D (fun k σ => (P k σ).mass a) (fun ω => (U ω).mass a))
    (g : ∀ a, Approx ν S l D (fun k σ => (Q k σ).mass a) (fun ω => (V ω).mass a)) :
    Approx ν S l D (fun k σ => Draw.variation (P k σ) (Q k σ))
      (fun ω => Draw.variation (U ω) (V ω)) :=
  sum Finset.univ (fun a _ => ((h a).sub (g a)).absolute)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Approx
