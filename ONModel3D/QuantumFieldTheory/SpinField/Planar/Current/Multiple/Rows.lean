module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Propagate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

/-!
# Independent widths with derivatives and directions

Every position derivative of the kernel is a fixed functional of one
active pair, with a polynomial cost in the smallest other width. The
positions and all unit directions belong to the uniform parameter.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function
open Current.SpinOne (spinState spinState_bound)
open Stress.Multiple.Difference (Rows width)
open scoped ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B a δ R : ℝ} {C S : Type} [Fintype C] [Fintype S] [DecidableEq C]

/-- One unit direction for every current. -/
abbrev Directions (C : Type) : Type := {v : C → Point 2 // ∀ c, radius (v c) = 1}

private def coefficient' (S : Type) [Fintype S] (Δ B q : ℝ) (w : C → ℝ) (i : C)
    (s : {c : C // c ≠ i} → Bool) : ℝ :=
  q ^ (((2:ℕ) + Fintype.card (Rest C S i) : ℝ) * Δ) * q ^ (-(2 * Δ - 2)) *
    ∏ c, (strength Δ B (w c.val) * sign (s c))

private def chartSet (S : Type) (q : ℝ) (v : C → Point 2) (w : C → ℝ) (i : C) :
    Set (C ⊕ S → Point 2) := {x | Exterior (frame S q i x + offset S q v w i)}

private theorem chartSet_open (q : ℝ) (v : C → Point 2) (w : C → ℝ) (i : C) :
    IsOpen (chartSet S q v w i) := exterior_open.preimage (by fun_prop)

private theorem piece_smooth (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (q : ℝ)
    (v : C → Point 2) (w : C → ℝ) (i : C) (l : Rest C S i → Fin 2) :
    ContDiffOn ℝ ∞ (fun x : C ⊕ S → Point 2 => outer K Δ l (frame S q i x + offset S q v w i))
      (chartSet S q v w i) :=
  (outer_smooth hc l).comp ((frame S q i).contDiff.add contDiff_const).contDiffOn fun _ hx => hx

private theorem vector_smooth (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (B q : ℝ)
    (v : C → Point 2) (w : C → ℝ) (l : S → Fin 2) (i : C) :
    ContDiffOn ℝ ∞ (exteriorVector K Δ B q v w l i) (chartSet S q v w i) :=
  ContDiffOn.sum fun s _ => (piece_smooth hc q v w i (restLabels i s l)).const_smul
    (coefficient' S Δ B q w i s)

private theorem vector_along (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (B q : ℝ)
    (v : C → Point 2) (w : C → ℝ) (l : S → Fin 2) (i : C) (L : List (C ⊕ S → Point 2))
    {x : C ⊕ S → Point 2} (hx : x ∈ chartSet S q v w i) :
    along L (exteriorVector K Δ B q v w l i) x =
      ∑ s, coefficient' S Δ B q w i s • along (L.map (frame S q i))
        (outer K Δ (restLabels i s l)) (frame S q i x + offset S q v w i) := by
  refine (along_sum Finset.univ (coefficient' S Δ B q w i) (chartSet_open q v w i)
    (fun s => piece_smooth hc q v w i (restLabels i s l)) L hx).trans ?_
  exact Finset.sum_congr rfl fun s _ => congrArg (coefficient' S Δ B q w i s • ·)
    (along_affine (frame S q i) (offset S q v w i) exterior_open (outer_smooth hc _) L x hx)

/-- Derivatives act on the exterior vector only. -/
theorem packed_along (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) {q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (ht' : q * t < 1) (B : ℝ) (v : C → Point 2) (w : C → ℝ) (l : S → Fin 2) (i : C)
    (hv : radius (v i) = 1) (L : List (C ⊕ S → Point 2)) {x : C ⊕ S → Point 2}
    (hx : Exterior (frame S q i x + offset S q v w i)) :
    along L (packed K Δ B v (update w i t) l) x =
      ⟪along L (exteriorVector K Δ B q v w l i) x,
        spinState (magneticExtension K) Δ B (q * t) (v i)⟫ := by
  have hc := magneticExtension_conformal hν hS h
  let T := (innerSL ℝ (E := Space (magneticExtension K) Δ)).flip
    (spinState (magneticExtension K) Δ B (q * t) (v i))
  have he : Set.EqOn (packed K Δ B v (update w i t) l)
      (fun y => T (exteriorVector K Δ B q v w l i y)) (chartSet S q v w i) :=
    fun y hy => packed_active hν hS h hq ht ht' B v w l i hv y hy
  exact (along_congr (chartSet_open q v w i) he L hx).trans
    (along_clm T (chartSet_open q v w i) (vector_smooth hc B q v w l i) L hx)

/-- The exterior cost of all derivatives is polynomial in the smallest width. -/
theorem vector_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ha : 0 < a) (ha' : a ≤ 1)
    (B : ℝ) (l : S → Fin 2) (i : C) (L : List (C ⊕ S → Point 2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ d : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ a → ∀ (v : Directions C) (w : C → ℝ),
      (∀ c, c ≠ i → w c ∈ Set.Icc δ (2*a)) → ∀ x : C ⊕ S → Point 2, Apart (32*a) x →
        (∀ k, radius (x k) ≤ R) →
        Exterior (frame S (8*a)⁻¹ i x + offset S (8*a)⁻¹ v.val w i) ∧
        ‖along L (exteriorVector K Δ B (8*a)⁻¹ v.val w l i) x‖ ≤ D * ((δ/(8*a))⁻¹) ^ d := by
  have hc := magneticExtension_conformal hν hS h
  let q := (8*a)⁻¹
  have hq : 0 < q := by positivity
  obtain ⟨D, hD, d, hd⟩ := outer_derivative (κ := Rest C S i) hν hS h
    (le_max_left 2 (q * (2*R+2))) (L.map (frame S q i))
  let A := q ^ (((2:ℕ) + Fintype.card (Rest C S i) : ℝ) * Δ) * q ^ (-(2 * Δ - 2))
  let e := (16*a) ^ (2*Δ-2) / |8 * Real.pi * B|
  let m := Fintype.card {c : C // c ≠ i}
  have hA : 0 ≤ A := by positivity
  have he : 0 ≤ e := by positivity
  refine ⟨Fintype.card ({c : C // c ≠ i} → Bool) * (A * e ^ m * D), by positivity, m + d, ?_⟩
  intro δ hδ hδa v w hw x hx hR
  obtain ⟨hs, hs'⟩ := rest_shell v.2 hδ hδa ha' hw hx hR
  have hu : 0 < δ/(8*a) := by positivity
  have hu' : δ/(8*a) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hx' := hs.exterior hu
  have hs₂ : Shell (δ/(8*a)) (max 2 (q * (2*R+2))) (frame S q i x + offset S q v.val w i) :=
    ⟨hs.apart, hs.lower, fun k => (hs.upper k).trans (le_max_right _ _)⟩
  refine ⟨hx', ?_⟩
  rw [vector_along hc B q v.val w l i L hx']
  refine (norm_sum_le _ _).trans ?_
  have hterm (s : {c : C // c ≠ i} → Bool) :
      ‖coefficient' S Δ B q w i s • along (L.map (frame S q i))
        (outer K Δ (restLabels i s l)) (frame S q i x + offset S q v.val w i)‖ ≤
      A * e ^ m * D * ((δ/(8*a))⁻¹) ^ (m + d) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcoef : |coefficient' S Δ B q w i s| ≤ A * (e * (δ/(8*a))⁻¹) ^ m := by
      rw [coefficient', abs_mul, abs_of_nonneg hA, Finset.abs_prod]
      refine mul_le_mul_of_nonneg_left ?_ hA
      refine (Finset.prod_le_prod₀ (fun c _ => abs_nonneg _) (fun c _ => ?_)).trans_eq
        (Finset.prod_const _)
      rw [abs_mul, sign_abs, mul_one]
      exact strength_bound h.lower (by linarith [h.upper]) B ha hδ hδa (hw _ c.2).1
    refine (mul_le_mul hcoef (hd _ hu hu' _ _ hs₂ hs') (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_pow, pow_add]
    ring
  refine (Finset.sum_le_sum fun s _ => hterm s).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
