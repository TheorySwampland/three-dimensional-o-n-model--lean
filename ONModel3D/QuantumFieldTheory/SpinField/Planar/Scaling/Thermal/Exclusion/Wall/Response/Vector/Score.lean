module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Annulus

/-! Replace the inner root by ordinary points, leaving the outer
root wired. The large-scale arm estimate uses only the density at
the actual outer radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_comm)
open Ring.Patch (oneRoot fixed tau_eq_fixed)
open Length
open Length.Weak (left mem_left mergedPos center_norm)
open Thermal.Dose.Transport (magnet magnet_pos)

variable {l m N : ℕ} {H : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K M : ℝ} {L : ℕ}

theorem level_eq (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    Weak.level betaChi r = magnet ν r := by
  have h := StatisticalMechanics.free_unique hν (XY.freeState_free betaChi_pos.le)
  subst ν
  rfl

theorem score_short (hν : IsFreeBoundaryState betaChi ν)
    (hl : 1 ≤ l) (hlm : l ≤ m) (hm : m ≤ 16*l) (N : ℕ) :
    score l m N ≤ 64 * (magnet ν m / magnet ν l) := by
  refine (score_le l m N).trans ?_
  have hp := magnet_pos hν hl
  have hq := magnet_pos hν (hl.trans hlm)
  rw [← mul_div_assoc,le_div_iff₀ hp,one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← level_eq hν l,← level_eq hν m,mul_pow,
    Weak.level_sq ⟨betaChi_pos,le_rfl⟩,Weak.level_sq ⟨betaChi_pos,le_rfl⟩,
    ← mul_div_assoc]
  have h₁ : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have h₂ : 0 < (m:ℝ) := Nat.cast_pos.mpr (hl.trans hlm)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm' : (m:ℝ) ≤ 16*l := by exact_mod_cast hm
  exact (mul_le_mul (Length.mono ⟨betaChi_pos,le_rfl⟩ hlm)
    (pow_le_pow_left₀ h₂.le hm' 3) (by positivity)
    (Length.positive ⟨betaChi_pos,le_rfl⟩ m).le).trans_eq (by ring)

theorem Remote.score_le (h : Remote H) (hH : 0 < H) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hL : 16 ≤ L) (hc : H^2 * slidingConstant ≤ L)
    (hν : IsFreeBoundaryState betaChi ν)
    (hl : 1 ≤ l) (hm : 16*l ≤ m) (hN : 3*l ≤ N)
    (hp : Weak.OnPeak (graph m N) (mergedPos l N) (Weak.sample N) none
      ((left l N).image some) betaChi K M L l) :
    score l m N ≤ Weak.bound H K M L * 7^3 * H * (magnet ν m / magnet ν l) := by
  have hu := (local_graph hl hm N).select (h.arm hl hm N) hp ⟨betaChi_pos,le_rfl⟩
    hH hK hM hL hc (D := 3*l) le_rfl (Weak.recover_sample hl)
  have hb := hu.trans (mul_le_mul_of_nonneg_left (h.row hH hl hm hN)
    (Weak.bound_pos _ _ _ _).le)
  have he : score l m N =
      fixed (graph m N) none ((left l N).image some) := tau_eq_fixed ..
  rw [← he, Weak.weight_eq ⟨betaChi_pos,le_rfl⟩ hl, level_eq hν, level_eq hν] at hb
  have ht := magnet_pos hν hl
  rw [← mul_div_assoc,le_div_iff₀ ht]
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hl : 0 < (l:ℝ)) 3)
  linarith only [hb]

/-- A one-root field trial only on sufficiently large records is
enough. Finitely many earlier records fit below a fixed threshold. -/
theorem peak_of_field (h : ∀ᶠ i : ℕ in atTop, Weak.Peak betaChi i →
    ∀ l m : ℕ, L*2^i ≤ l → 16*l ≤ m → ∀ z ∈ Weak.zone l (2^i),
      Source.Field (graph m (4*m)) 1 none ((left l (4*m)).image some)
        (fun y => mergedPos l (4*m) y-z ∈ box (2^i))
        (fun y => mergedPos l (4*m) y-z ∈ box (3*2^i))
        (Weak.level betaChi (2^i))
        (K * (Weak.row (graph m (4*m)) (Weak.sample (4*m)) none z (3*2^i) /
          (box (3*2^i)).card))) :
    ∃ M > (0:ℝ), ∀ l m : ℕ, 16*l ≤ m →
      Weak.OnPeak (graph m (4*m)) (mergedPos l (4*m)) (Weak.sample (4*m)) none
        ((left l (4*m)).image some) betaChi K M L l := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  have hb : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩
  refine ⟨X betaChi (2^n),Length.positive hb _,fun l m hm i hi hp hv => ?_⟩
  have hil : n ≤ i := by
    by_contra! hl
    have hv' : (1:ℝ) ≤ ((2^i:ℕ):ℝ) := by exact_mod_cast one_le_pow₀ one_le_two
    refine hv.not_ge ((div_le_self (Length.positive hb _).le hv').trans ?_)
    exact Length.mono hb (Nat.pow_le_pow_right (by decide) hl.le)
  exact Weak.trial_of_field (hn i hil hp l m hi hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
