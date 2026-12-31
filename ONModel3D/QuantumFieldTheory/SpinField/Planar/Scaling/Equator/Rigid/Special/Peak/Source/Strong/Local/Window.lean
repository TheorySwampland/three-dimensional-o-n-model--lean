module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exponential price also covers coarse meshes. Only finitely
many radii miss the asymptotic bound, where the finite spin sum
has a deterministic bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Local

open NonGaussian Filter MeasureTheory Real Set StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B C : ℝ}
    {s : ℕ} {a b : Site → ℝ}

private theorem coarse (D : Finset Site) (x : Site) (a : Site → ℝ) (hb : 0 ≤ b)
    (h : ∀ y, b y ≤ B) (hs : ∀ y ∉ move x (box s), b y = 0) (hB : 0 ≤ B) :
    Price.mean D a (Price.envelope 1 (Price.probe D b)) ≤ exp (2 * ((box s).card * B)) := by
  have hh := Price.envelope_bounded (Price.probe_bounded D b) 1
  suffices ∀ σ, |Price.envelope 1 (Price.probe D b) σ| ≤ exp (2 * ((box s).card * B)) by
    have h₀ : (fun σ => |Price.envelope 1 (Price.probe D b) σ|) =
        Price.envelope 1 (Price.probe D b) := funext fun σ => abs_exp _
    rw [← h₀]
    exact Price.mean_abs_le D a hh this
  intro σ
  rw [Price.envelope,abs_exp,div_one,exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  let E := D ∩ move x (box s)
  have he : Price.probe D b σ = ∑ y ∈ E, b y * (σ y).val 0 := by
    unfold Price.probe
    exact (Finset.sum_subset (show E ⊆ D from Finset.inter_subset_left)
      fun y hy hy' => by
        rw [hs y (fun he => hy' (Finset.mem_inter.mpr ⟨hy,he⟩)),zero_mul]).symm
  rw [he]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (g := fun _ => B) fun y _ => ?_).trans ?_)
  · have hu : ‖(σ y).val 0‖ ≤ 1 :=
      (PiLp.norm_apply_le _ 0).trans_eq (norm_eq_of_mem_sphere _)
    rw [abs_mul,abs_of_nonneg (hb y),← Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (hb y) hu).trans (h y)
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc := Finset.card_le_card (show E ⊆ move x (box s) from Finset.inter_subset_right)
  rw [move,Finset.card_map] at hc
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hB

def Uniform (ν : ProbabilityMeasure (SpinConfiguration 2)) (B C : ℝ) : Prop :=
  ∀ {s : ℕ}, 0 < s → ∀ (x : Site) (D : Finset Site) {a b : Site → ℝ}, 0 ≤ a → 0 ≤ b →
    (∀ y, a y ≤ B / Report.unit ν s) → (∀ y, b y ≤ B / Report.unit ν s) →
    (∀ y ∉ move x (box s), b y = 0) →
    Price.mean D a (Price.envelope 1 (Price.probe D b)) ≤ C

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hB : 0 ≤ B) :
    ∃ C ≥ (1:ℝ), Uniform ν B C := by
  obtain ⟨C,_,hc⟩ := Price.local_bound hν (show 0 ≤ 3*B by positivity)
  obtain ⟨N,hn⟩ := eventually_atTop.mp hc
  let cost (s : ℕ) := exp (2 * ((box s).card * (B / Report.unit ν s)))
  let M := ∑ s ∈ Finset.range N, cost s
  refine ⟨max 1 (max M (2*C)),le_max_left ..,?_⟩
  intro s hs x D a b ha hb ha' hb' hx
  apply le_trans _ (le_max_right ..)
  have hu := Report.unit_pos hν hs
  rcases le_or_gt N s with he|he
  · apply le_trans _ (le_max_right ..)
    apply Price.Exponential.bound (X := Price.probe D b) (r := 1)
    refine (hn s he).exponential x D ⟨one_pos,le_rfl⟩ ha hb
      (fun y _ => ?_) hx (fun y _ => ?_)
    · rw [le_div_iff₀ hu]
      linarith only [(le_div_iff₀ hu).mp (ha' y),hB]
    rw [div_one,le_div_iff₀ hu,add_mul,mul_assoc]
    linarith only [(le_div_iff₀ hu).mp (ha' y),(le_div_iff₀ hu).mp (hb' y)]
  apply le_trans _ (le_max_left ..)
  exact (coarse D x a hb hb' hx (div_nonneg hB hu.le)).trans
    (Finset.single_le_sum (f := cost) (fun i _ => (exp_pos _).le) (Finset.mem_range.mpr he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Local
end
