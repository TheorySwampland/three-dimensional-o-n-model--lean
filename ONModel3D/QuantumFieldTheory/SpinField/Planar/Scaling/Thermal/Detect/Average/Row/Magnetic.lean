module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Past
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The exact two-point matrix on grid labels obeys the costs used in
the plan, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Row

section

variable {β : ℝ}

open Finset Scale
open NonGaussian.Threshold (axial axial_pos axial_nonneg axial_antitone)
open Budget.Geometry (location)
open Trial.Magnetic (Tag)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)
    {W : Finset Site}

theorem length_pos (i : ℕ) : 1 ≤ t.length i :=
  radius_pos t.resolution.inner t.size.one
    (add_nonneg (Grid.Past.height_nonneg t i) t.resolution.reserve.le)

theorem length_le {i : ℕ} (hi : i < t.f) : t.length i ≤ Scale.radius t.r N 1 :=
  radius_mono _ t.size.one (t.resolution.level t.stop hi).half

theorem reopen_le {i : ℕ} (hi : i < t.f) : t.reopen i ≤ Scale.radius t.r N 1 := by
  have h := (t.reopen_small i).trans (radius_mono _ t.size.one (t.height_le_one hi.le))
  omega

theorem extent_le {i : ℕ} (hi : i < t.f) : t.extent i ≤ Scale.radius t.r N 1 :=
  radius_mono _ t.size.one (t.height_le_one hi)

/-- Old centers in one visit are both near the same current center. -/
theorem reach_le {i : ℕ} (hi : i < t.f) {ω : t.Ω W} {z : t.Stops W}
    {a b c : ↥(t.B W)} (ha : a ∈ t.past ω z i b) (hc : c ∈ t.past ω z i b) :
    t.reach ω z a c ≤ Scale.radius t.r N 1 := by
  obtain ⟨_,ha',_,hai⟩ := Grid.Past.past_mem t ha
  obtain ⟨_,hc',_,hci⟩ := Grid.Past.past_mem t hc
  refine max_le (max_le (length_le t (hai.trans hi)) (length_le t (hci.trans hi)))
    (Nat.floor_mono ?_)
  rw [dist_comm] at hc'
  refine (dist_triangle _ _ _).trans ((add_le_add ha' hc').trans ?_)
  rw [← two_mul,mul_left_comm,Grid.Past.height_succ t]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right (show 2 ≤ N^t.β by linarith only [t.large])
    (Real.rpow_nonneg t.size.base.le _)).trans ?_
  rw [← Real.rpow_add t.size.base]
  exact Real.rpow_le_rpow_of_exponent_le t.size.one
    (by linarith only [(t.layer_bound _ (t.layer_mem hi)).2,t.pos])

theorem diagonal (ω : t.Ω W) (b : ↥(t.B W)) (i : ℕ) (hi : i < t.f) :
    B ν (t.tag W ω b i) (t.tag W ω b i) ≤ constant t.C * omega t.α (step t.J) N ^ 2 := by
  have hν := t.resolution.growth.free
  have hh := near t.resolution.growth (length_pos t i) (length_le t hi) (t.tag W ω b i) (t.tag W ω b i)
    (o := Geometry.location t.r ω b) (r := t.length i) rfl (by omega)
  refine hh.trans_eq ?_
  change |t.strength i| * |t.strength i| * (constant t.C * NonGaussian.Threshold.axial ν (t.length i)) = _
  rw [← sq,sq_abs,Grid.strength,trialWeight,div_pow,Scale.leg_sq hν]
  change _ / NonGaussian.Threshold.axial ν (t.length i) * _ = _
  rw [mul_left_comm,div_mul_cancel₀ _ (hν.axial_pos _).ne']

theorem pair_entry (ω : t.Ω W) (z : t.Stops W) (b c : ↥(t.B W))
    (hT : t.reach ω z b c ≤ Scale.radius t.r N 1) :
    B ν (t.tag W ω b (z b).val) (t.tag W ω c (z c).val) ^ 2 ≤
      constant t.C ^ 2 * (t.strength (z b).val * t.strength (z c).val *
        NonGaussian.Threshold.axial ν (t.reach ω z b c))^2 := by
  have hd : 1 ≤ t.reach ω z b c :=
    (length_pos t (z b).val).trans ((le_max_left ..).trans (le_max_left ..))
  have hh := windows t.resolution.growth hd hT (t.tag W ω b (z b).val) (t.tag W ω c (z c).val)
    (o := Geometry.location t.r ω b) (p := Geometry.location t.r ω c)
    (r := t.length (z b).val) (s := t.length (z c).val) rfl rfl rfl
  refine (pow_le_pow_left₀ (nonneg t.resolution.growth.free _ _) hh 2).trans_eq ?_
  simp only [mul_pow,sq_abs]
  change t.strength (z b).val ^ 2 * t.strength (z c).val ^ 2 * _ = _
  ring

theorem trial_entry (ω : t.Ω W) (b : ↥(t.B W)) (i : ℕ) (hi : i < t.f) (j : Trial.Magnetic.Tag) :
    B ν (t.tag W ω b i) j ^ 2 ≤ constant t.C ^ 2 *
      (j.2.2^2 * NonGaussian.Threshold.axial ν (max 1 (Scale.radius t.r N (t.height i - t.σ)))) := by
  have hν := t.resolution.growth.free
  have hg := hν.axial_pos (t.length i)
  have hs : t.strength i ^ 2 * NonGaussian.Threshold.axial ν (t.length i) ≤ 1 :=
    (le_div_iff₀ hg).mp (Grid.Past.strength_sq t i)
  have hr : max 1 (Scale.radius t.r N (t.height i - t.σ)) ≤ t.length i := by
    refine max_le (length_pos t i) (radius_mono t.r t.size.one ?_)
    exact (sub_le_self _ t.resolution.reserve.le).trans
      (le_add_of_nonneg_right t.resolution.reserve.le)
  rw [symm ν]
  have hh := near t.resolution.growth (length_pos t i) (length_le t hi) j (t.tag W ω b i)
    (o := Geometry.location t.r ω b) (r := t.length i) rfl (by omega)
  refine (pow_le_pow_left₀ (nonneg hν _ _) hh 2).trans ?_
  simp only [mul_pow,sq_abs]
  change j.2.2^2 * t.strength i ^ 2 * _ ≤ _
  have ht := (mul_le_of_le_one_left hg.le hs).trans (hν.axial_antitone hr)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) (sq_nonneg _))

end

section

variable {β : ℝ}

open Finset Scale
open NonGaussian.Threshold (axial axial_nonneg)
open Trial.Magnetic (Tag)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid β ν R N}
    {W : Finset Site} {ω : t.Ω W} {z : t.Stops W}
    {b : ↥(t.B W)} {A : Finset Trial.Magnetic.Tag} {S : Finset ↥(t.B W)} {i : ℕ}

theorem record_le (h : A ⊆ t.record W ω z S) (F : Trial.Magnetic.Tag → ℝ) (hf : ∀ j, 0 ≤ F j) :
    (∑ j ∈ A, F j) ≤ ∑ a ∈ S, F (t.tag W ω a (z a).val) := by
  refine (sum_le_sum_of_subset_of_nonneg h (fun j _ _ => hf j)).trans ?_
  rw [Grid.record,sum_image]
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hf _)
  · exact fun _ _ _ _ he => (t.tag_index he).1

theorem erase_subset (h : A ⊆ t.record W ω z S) (a : ↥(t.B W)) :
    A.erase (t.tag W ω a (z a).val) ⊆ t.record W ω z (S.erase a) := by
  intro j hj
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  obtain ⟨c,hc,hz,rfl⟩ := t.mem_record.mp (h hj')
  exact t.mem_record.mpr ⟨c,mem_erase.mpr ⟨fun e => hne (by rw [e]),hc⟩,hz,rfl⟩

theorem weight (h : A ⊆ t.record W ω z S) (d : ℕ) :
    (∑ j ∈ A, j.2.2^2 * NonGaussian.Threshold.axial ν d) ≤ ∑ a ∈ S, (t.strength (z a).val)^2 * NonGaussian.Threshold.axial ν d :=
  record_le h (fun j => j.2.2^2 * NonGaussian.Threshold.axial ν d)
    (fun _ => mul_nonneg (sq_nonneg _) (Row.axial_nonneg t.resolution.growth.free _))

theorem old (hi : i < t.f) (h : A ⊆ t.record W ω z (t.past ω z i b)) :
    (∑ j ∈ A, ∑ k ∈ A.erase j, B ν j k ^ 2) ≤
      constant t.C ^ 2 * t.pairFee ω z i b := by
  refine (record_le h (fun j => ∑ k ∈ A.erase j, B ν j k ^ 2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [Grid.pairFee,mul_sum]
  refine sum_le_sum fun a ha => ?_
  refine (record_le (Row.erase_subset h a) (fun k => B ν (t.tag W ω a (z a).val) k ^ 2)
    (fun _ => sq_nonneg _)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun c hc => pair_entry t ω z a c (reach_le t hi ha (mem_erase.mp hc).2)

theorem trial (hi : i < t.f) (h : A ⊆ t.record W ω z (t.past ω z i b)) :
    (∑ j ∈ A, B ν (t.tag W ω b i) j ^ 2) ≤
      constant t.C ^ 2 * t.boundaryFee ω z i b := by
  refine (record_le h (fun j => B ν (t.tag W ω b i) j ^ 2)
    (fun _ => sq_nonneg _)).trans ?_
  rw [Grid.boundaryFee,mul_sum]
  exact sum_le_sum fun _ _ => trial_entry t ω b i hi _

theorem old_diagonal (h : A ⊆ t.record W ω z S) {j : Trial.Magnetic.Tag} (hj : j ∈ A) :
    B ν j j ≤ constant t.C * omega t.α (step t.J) N ^ 2 := by
  obtain ⟨c,_,hc,rfl⟩ := t.mem_record.mp (h hj)
  exact diagonal t ω c _ hc

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row
end
