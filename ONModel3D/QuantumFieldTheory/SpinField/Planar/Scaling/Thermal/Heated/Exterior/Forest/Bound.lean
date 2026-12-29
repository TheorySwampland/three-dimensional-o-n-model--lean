module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Bound

/-! At the chosen packing scale two fixed magnetic labels cannot
belong to the same cluster. The correction then charges exactly one
tree per surviving part, with no new factorial. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Thermal.Dose.Forest
open scoped Topology

open Critical NonGaussian Finset
open Thermal.Dose.Cumulant (Tree Low branch Near mark Separated)
open Thermal.Dose.Induction (fee fee_pos pay half_scale small_cost)
open Thermal.Dose.Prediction (radius scale scale_active scale_inactive shell_large shell_single)
open Thermal.Dose.Transport (Sharp Point Control body legs price)
open Stress.Fixed (prediction)

variable {I : Type} [Fintype I] [DecidableEq I]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
    {R M K k : ℕ} {a B η c D H U W : ℝ} {x : I → LatticeBond}
    {r : I → ℝ} {A : Finset I} {z : I}

open Thermal.Dose.Cumulant (block near_exists group_exists_packed mem_fiber fiber
  sum_complete paste mem_choices distance)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)

variable {d E : ℝ}

/-- The empty magnetic and empty thermal words have unit coefficient. -/
theorem empty_bound [IsEmpty I] (q : I → Prop) [DecidablePred q] (f : I → Fin 2) :
    Envelope R K a D x (∫ σ, colour ν T M R K x q f univ σ ∂ν.toMeasure) := by
  classical
  refine ⟨fun _ => 1,fun i => isEmptyElim i,?_⟩
  have hu : (∅ : Finset I) ∈ roots I K := by simp [roots]
  let p : ↥((∅ : Finset I)ᶜ) → I := Subtype.val
  have hp : p ∈ parents (∅ : Finset I) :=
    mem_filter.mpr ⟨mem_univ _,fun i => isEmptyElim i,fun i => isEmptyElim i,
      fun i => isEmptyElim i.val⟩
  simp only [Fintype.card_eq_zero,pow_zero,one_mul]
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) hu)
  refine le_trans ?_ (single_le_sum (fun _ _ => (Real.exp_pos _).le) hp)
  open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition in
    simp [colour,Thermal.Dose.Cumulant.corrected,wick,Series.mul_empty,power]

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R)
    (hk : 0 < k) (ha : 0 ≤ a) (hc : 0 < c) (hH : 0 ≤ H) (hU : 0 ≤ U)
    (hD : 1 ≤ D) (hd : c*H*W ≤ D) (hu : U*W ≤ D)
    (hw : Control ν a W) (hs : Sharp ν T M R K k a H) (hp : Point ν T M R K U)
    (hc' : ∀ m ≥ k, Cost betaChi (box (4*m)) (box m) (cubeWall (4*m)) c)
    (hE : 0 ≤ E) (hl : Low ν T M R K a E)
    (hK : 0 < K) (hB : 1 ≤ B) (hb : 64 * (k:ℝ) ≤ B)
    (hη : 0 < η) (ht : (B+2)^(2*K)*η < 1) (hy : (B+2)^K*η < d)
    (q : I → Prop) [DecidablePred q] (f : I → Fin 2)
    (hsep : ∀ i l, ¬q i → ¬q l → i ≠ l → d * R ≤ gap (x i) (x l)) :
    Envelope R K a (max (E * mark 1 a η) (fee k η a D)) x
      (∫ σ, colour ν T M R K x q f univ σ ∂ν.toMeasure) := by
  cases isEmpty_or_nonempty I with
  | inl h => exact empty_bound q f
  | inr h =>
    have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
    obtain ⟨r,hr⟩ := near_exists hR' hK x
    obtain ⟨g,hg,hh⟩ := group_exists_packed hr hK hB hη ht
    have hi (i l) (hi : ¬q i) (hl : ¬q l) (he : g i = g l) : i = l := by
      by_contra hn
      have h₁ := hh (g i) R (fun j _ => (hr.2 j).1) i (mem_fiber.mpr rfl)
        l (mem_fiber.mpr he.symm)
      rw [distance,ite_eq_right hn] at h₁
      have h₂ := pow_le_pow_right₀ (le_add_of_le_of_nonneg hB (by norm_num : (0:ℝ) ≤ 2))
        (hg.1 (g i))
      exact (hsep i l hi hl hn).not_gt (h₁.trans_lt
        (mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_right h₂ hη.le).trans_lt hy) hR'))
    obtain ⟨j,hj⟩ := select_colour hi f
    have h₀ : 0 ≤ E * mark 1 a η := mul_nonneg hE (Real.exp_pos _).le
    have hf := fee_pos k η a (zero_lt_one.trans_le hD)
    refine ⟨r,hr.1,?_⟩
    rw [expansion hj]
    refine sum_complete (pow_nonneg (le_max_of_le_left h₀) _) hg.1 _ fun u hmem => ?_
    have h' := mem_choices.mp hmem
    exact paste h₀ hf.le (fun A hA =>
      hl.crossing hR ha hE hη hr hg (h' A hA).2.2 (h' A hA).2.1)
      (product hν hR hk ha hc hH hU hD hd hu hw hs hp hc' hB hb hη hr hg q j u.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest
