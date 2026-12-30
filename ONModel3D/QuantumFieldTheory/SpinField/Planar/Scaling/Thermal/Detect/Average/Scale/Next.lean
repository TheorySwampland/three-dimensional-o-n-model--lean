module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Next
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Gaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Average the next magnetic fee over all remaining blocks, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics MeasureTheory Scale NonGaussian
open NonGaussian.Threshold (axial_pos boxSum_pos)

variable {ν : State} {R : ℕ} {N A : ℝ} (t : Grid β ν R N) {U : Finset Site} {c : Site}

theorem next_price (S : Finset ↥(t.B U)) (V : Finset Site) (H : Site → t.Ω U → ℝ)
    (hh : ∀ x ∈ V, Unseen t.k S (H x)) (hp : ∀ x ∈ V, ∀ ω, 0 ≤ H x ω)
    (hb : (∑ x ∈ V, ∫ ω, H x ω ∂(t.law U).toMeasure) ≤
      A * (boxSum ν R / precision t.α ν R t.r)) :
    (∑ x ∈ V, ∫ ω, H x ω * t.pending S x ω ∂(t.law U).toMeasure) ≤
      512000 * A * ((S.card:ℝ)⁻¹ * factor ν R t.r N t.α t.J t.f) := by
  have hn := t.size.base
  refine (sum_le_sum fun x hx => t.pending_le (hh x hx) (hp x hx) x).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hb (mul_nonneg (by positivity) t.moment_nonneg)).trans_eq ?_
  unfold factor δ
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem terminal_price (hu : U ⊆ move c (box (2*R))) :
    ((t.B U).card:ℝ) * survive t.α (step t.J) (Q ν t.r N) (D ν t.r N) N t.f ≤
      343 * N^(-epsilon t.α) := by
  refine (mul_le_mul_of_nonneg_right (t.size.candidates hu)
    (survive_pos t.size.base ..).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.stop.terminal t.size.one) (by norm_num)

theorem restore_price (hu : U ⊆ move c (box (2*R))) {K : ℝ} (hk : 1 ≤ K)
    (hr : K * N^t.σ ≤ t.r) :
    (∑ i ∈ range t.f, ((t.B U).card:ℝ) *
      survive t.α (step t.J) (Q ν t.r N) (D ν t.r N) N i *
      whiteCost ν R t.r N t.α (step t.J) K (t.height i)) ≤
      343 * (t.J * allowance t.α t.C K N) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (t.resolution.restore_sum t.stop t.ratio hk hr) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hν := t.resolution.growth.free
  have hw := Scale.density_pos hν t.α t.size.positive t.outer
  have ha := (hν.axial_pos (nearRadius t.r N t.α (step t.J) K (t.height i))).le
  have hn := t.size.base
  have hc : 0 ≤ whiteCost ν R t.r N t.α (step t.J) K (t.height i) := by
    unfold whiteCost
    positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (t.size.candidates hu)
    (survive_pos t.size.base ..).le) hc).trans_eq (by unfold δ height; ring)

end

section

variable {β : ℝ}

open Finset MeasureTheory Scale StatisticalMechanics

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site} {i j : ℕ}

theorem joint_survival (S : Finset ↥(t.B U)) (n : ↥(t.B U) → ℕ)
    (hn : ∀ b ∈ S, n b ≤ t.f) :
    (t.exits U).real {z | ∀ b ∈ S, n b ≤ (z b).val} = ∏ b ∈ S, t.survival (n b) := by
  let F (b : ↥(t.B U)) := {i : t.StopIndex | n b ≤ i.val}
  change (t.exits U).real ((S : Set ↥(t.B U)).pi F) = _
  rw [Measure.real,exits,Measure.pi_pi_finset,ENNReal.toReal_prod]
  exact prod_congr rfl fun b hb => t.firstExit_tail (hn b hb)

theorem alive_probability (hi : i ≤ t.f) (b : ↥(t.B U)) :
    (t.exits U).real {z | b ∈ t.alive i z} = t.survival i := by
  simpa [t.mem_alive] using t.joint_survival {b} (fun _ => i) (fun _ _ => hi)

theorem pair_probability (hi : i ≤ t.f) (hj : j ≤ t.f) {a b : ↥(t.B U)} (hne : a ≠ b) :
    (t.exits U).real {z | a ∈ t.alive i z ∧ b ∈ t.alive j z} = t.survival i * t.survival j := by
  have ht := t.joint_survival {a,b} (fun x => if x = a then i else j)
    (fun x _ => by split <;> assumption)
  simpa [t.mem_alive,hne,hne.symm] using ht

variable {c : Site}

theorem terminal_probability (hu : U ⊆ move c (box (2*R))) :
    (t.exits U).real {z | (t.alive t.f z).Nonempty} ≤ 343 * N^(-epsilon t.α) := by
  rw [show {z : t.Stops U | (t.alive t.f z).Nonempty} =
    ⋃ b, {z | b ∈ t.alive t.f z} by ext; simp [Finset.Nonempty]]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simp only [t.alive_probability le_rfl,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact t.terminal_price hu

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.MagneticPrice

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice

section

variable {β : ℝ}

open Finset MeasureTheory Scale NonGaussian
open Trial.Magnetic (Tag)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid β ν R N} {U V : Finset Site}
    {F : Finset Trial.Magnetic.Tag → ℝ} {E A : ℝ} (p : t.MagneticPrice U V F E A)
    {S T : Finset ↥(t.B U)}

theorem fee_sum (S T : Finset ↥(t.B U)) (ω : t.Ω U) (z : t.Stops U) :
    (∑ b ∈ T, p.fee S ω z b) / (T.card:ℝ) =
      ∑ x ∈ V, p.H (t.record U ω z S) x * t.pending T x ω := by
  unfold fee pending
  rw [sum_comm,sum_div]
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,sum_comm,mul_sum,sum_div]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  ring

theorem average_fee (hst : Disjoint S T) :
    (∑ b ∈ T, ∫ ω, ∫ z, p.fee S ω z b ∂t.exits U ∂(t.law U).toMeasure) / (T.card:ℝ) ≤
      512000 * A * ((T.card:ℝ)⁻¹ * factor ν R t.r N t.α t.J t.f) := by
  let H (x : Site) (ω : t.Ω U) := ∫ z, p.H (t.record U ω z S) x ∂t.exits U
  have hh (x : Site) (_ : x ∈ V) : Unseen t.k T (H x) := by
    intro b hb ω q
    unfold H
    simp_rw [t.record_redraw (disjoint_right.mp hst hb)]
  have hp (x : Site) (hx : x ∈ V) (ω : t.Ω U) : 0 ≤ H x ω :=
    integral_nonneg fun z => p.nonneg _ (p.record_inside ω z S) x hx
  have ht : (∑ x ∈ V, ∫ ω, H x ω ∂(t.law U).toMeasure) ≤
      A * (boxSum ν R / precision t.α ν R t.r) := by
    rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    have h (ω : t.Ω U) :
        ∑ x ∈ V, H x ω ≤ A * (boxSum ν R / precision t.α ν R t.r) := by
      unfold H
      rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      exact (integral_mono Integrable.of_finite Integrable.of_finite
        (fun z => p.budget _ (p.record_inside ω z S))).trans_eq (by simp)
    exact (integral_mono Integrable.of_finite Integrable.of_finite h).trans_eq (by simp)
  refine le_trans (le_of_eq ?_) (t.next_price T V H hh hp ht)
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite),← integral_div,
    ← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  dsimp only
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite),← integral_div]
  simp_rw [p.fee_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact sum_congr rfl fun x _ => integral_mul_const _ _

include p in
theorem choose (hst : Disjoint S T) (hne : T.Nonempty) :
    ∃ b ∈ T, t.readPrice U F (insert b S) ≤ t.readPrice U F S + E +
      512000 * A * ((T.card:ℝ)⁻¹ * factor ν R t.r N t.α t.J t.f) := by
  have ht := (div_le_iff₀ (Nat.cast_pos.mpr hne.card_pos : 0 < (T.card:ℝ))).mp (p.average_fee hst)
  rw [mul_comm _ (T.card:ℝ),← nsmul_eq_mul,← sum_const] at ht
  obtain ⟨b,hb,h⟩ := exists_le_of_sum_le hne ht
  exact ⟨b,hb,(p.append (disjoint_right.mp hst hb)).trans (add_le_add le_rfl h)⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.MagneticPrice
end
