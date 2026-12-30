module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Direction.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! The derivative tests of a single heat mark along rays. At every order the
bound is uniform in the outer radius, so no power of the radius is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Critical Filter Set QFTInfra.Foundation
open Direction (ray interval)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u : ℕ → ℕ} {t : ℝ} {P Q : FieldLaw 2} {E : Heat.SingleBond}

theorem tests (B : Base ν S hS p) (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (ht : 0 < t)
    (he : Heat.Insertion h E) (N : ℕ) : Direction.Tests E N 0 := by
  intro n
  choose M hM hb using mixed_bound B h ht he 2
  have hm := margin_pos N
  let D := ∑ k ∈ Finset.range (n+1), M k
  refine ⟨margin N / 8,D,by positivity,by linarith only [hm],
    Finset.sum_pos (fun k _ => hM k) ⟨0,by simp⟩,?_⟩
  filter_upwards [eventually_far N,eventually_ge_atTop (40 / margin N)] with s hs hs' x z hz
  have hs₀ := hs.positive
  let σ := margin N * s
  have hσ : 40 ≤ σ := by
    rw [div_le_iff₀ hm,mul_comm] at hs'
    exact hs'
  have hsep := hs.separated x hz
  let y : Config 2 2 := ![x.left,x.right]
  have hzy (i : Fin 2) : σ ≤ dist z (y i) := by
    fin_cases i
    · exact hsep.2.2.1
    exact hsep.2.2.2
  have hlr : σ ≤ dist x.left x.right := by
    have h₁ := Collision.Ring.radius_le_two_norm (x.left - x.right)
    have h₂ : s / (N+1) ≤ Critical.Interaction.radius (x.left - x.right) := x.gap.1
    have h₃ : 4 * σ = s / (N+1) := by
      unfold σ margin
      field_simp
    rw [dist_eq_norm]
    have h₄ : 0 < σ := by linarith only [hσ]
    linarith only [h₁,h₂,h₃,h₄]
  have hyy (i j : Fin 2) (hij : i ≠ j) : σ ≤ dist (y i) (y j) := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hlr
    · exact hlr.trans_eq (dist_comm _ _)
    exact (hij rfl).elim
  rw [Real.rpow_zero,mul_one]
  intro k hk x' hx' v hv
  let V : Point 2 := (margin N / 8 * s) • v
  have hV : ‖V‖ ≤ σ/8 := by
    have hv' : ‖v‖ ≤ 1 := by simpa [Heat.Ball.unit] using hv
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    refine (mul_le_of_le_one_right (by positivity) hv').trans_eq ?_
    unfold σ
    ring
  let g : ℝ → ℝ := fun x => E 2 (Heat.Sign.neutral 1) y (z + x • V) 0
  have hg : (fun t => Heat.Insertion.pair E (x.left,x.right) (z + (margin N / 8 * s * t) • v)) = g := by
    funext t
    change E 2 _ _ _ 0 = E 2 _ _ _ 0
    congr 2
    rw [smul_smul,mul_comm t]
  have hsl : Slopes (-1) 2 (n+1) M (1/((n:ℝ)+2)) g := by
    intro l hl hη x₁ hx₁ hx₂
    have hsum₀ : 0 ≤ l.sum := List.sum_nonneg fun η h => (hη η h).1.le
    have hsum : l.sum ≤ 1 := by
      have h₁ := List.sum_le_length_nsmul l (1/((n:ℝ)+2)) fun η h => (hη η h).2
      rw [nsmul_eq_mul] at h₁
      have h₂ : (l.length:ℝ) ≤ n + 1 := by exact_mod_cast hl
      refine h₁.trans ?_
      rw [mul_one_div,div_le_one (by positivity)]
      linarith only [h₂]
    exact hb l.length (Heat.Sign.neutral 1) y z V σ hσ hzy hyy hV l rfl (fun η h => (hη η h).1)
      hsum x₁ (abs_le.mpr ⟨by linarith only [hx₁],by linarith only [hx₂,hsum₀]⟩)
  have hfin := smooth hsl (by positivity) k hk x' hx'.1 hx'.2
  have hr (j : ℕ) (w : ℝ) : ray (Heat.Insertion.pair E (x.left,x.right)) z (margin N / 8 * s) j w v =
      iteratedDeriv j g w := by
    unfold ray
    rw [hg]
  refine ⟨?_,fun hk' => ?_⟩
  · rw [hr,Real.norm_eq_abs]
    exact hfin.1.trans (Finset.single_le_sum (f := M) (fun j _ => (hM j).le)
      (Finset.mem_range.mpr (by omega)))
  simp only [hr]
  exact hfin.2 hk'

/-- The direction tests with a power chosen before the order. -/
theorem exists_tests (B : Base ν S hS p) (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (ht : 0 < t)
    (he : Heat.Insertion h E) : ∀ N : ℕ, ∃ M, Direction.Tests E N M :=
  fun N => ⟨0,tests B h ht he N⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
