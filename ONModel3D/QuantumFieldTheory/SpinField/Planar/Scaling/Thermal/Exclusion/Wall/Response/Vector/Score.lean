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

private theorem magnet_bound {b : ℕ} {d : ℝ} (hd : 0 ≤ d) (hbd : (b:ℝ)^3 = d^2)
    (hν : IsFreeBoundaryState betaChi ν)
    (hl : 1 ≤ l) (hlm : l ≤ m) (hm : m ≤ b*l) :
    magnet ν l ≤ d * magnet ν m := by
  have hq := magnet_pos hν (hl.trans hlm)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← level_eq hν l,← level_eq hν m,mul_pow,
    Weak.level_sq ⟨betaChi_pos,le_rfl⟩,Weak.level_sq ⟨betaChi_pos,le_rfl⟩,
    ← mul_div_assoc]
  have h₁ : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have h₂ : 0 < (m:ℝ) := Nat.cast_pos.mpr (hl.trans hlm)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm' : (m:ℝ) ≤ b*l := by exact_mod_cast hm
  exact (mul_le_mul (Length.mono ⟨betaChi_pos,le_rfl⟩ hlm)
    (pow_le_pow_left₀ h₂.le hm' 3) (by positivity)
    (Length.positive ⟨betaChi_pos,le_rfl⟩ m).le).trans_eq (by rw [mul_pow,hbd]; ring)

theorem score_short (hν : IsFreeBoundaryState betaChi ν)
    (hl : 1 ≤ l) (hlm : l ≤ m) (hm : m ≤ 16*l) (N : ℕ) :
    score l m N ≤ 64 * (magnet ν m / magnet ν l) := by
  refine (score_le l m N).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (magnet_pos hν hl),one_mul]
  exact magnet_bound (b := 16) (d := 64) (by norm_num) (by norm_num) hν hl hlm hm

theorem Face.magnet_le (hν : IsFreeBoundaryState betaChi ν)
    (hl : 1 ≤ l) (hlm : l ≤ m) (hm : m ≤ 64*l) :
    magnet ν l ≤ 512 * magnet ν m :=
  magnet_bound (b := 64) (d := 512) (by norm_num) (by norm_num) hν hl hlm hm

theorem Face.estimate {S : Finset ↥(box N)} (h : Remote H) (hH : 0 < H) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hL : 16 ≤ L) (hc : H^2 * slidingConstant ≤ L)
    (hν : IsFreeBoundaryState betaChi ν)
    (hl : 1 ≤ l) (hm : 16*l ≤ m) (hN : 3*l ≤ N)
    (hs : S ⊆ outside m N)
    (hp : Weak.OnPeak (Face.block S) (mergedPos l N) (Weak.sample N) none
      ((left l N).image some) betaChi K M L l) :
    Ring.Patch.τ (freeGraph betaChi_pos.le (box N)) S (left l N) ≤
      Weak.bound H K M L * 7^3 * H * (magnet ν m / magnet ν l) := by
  have hu := (Face.local_graph hl hm hs).select (Face.arm h hl hm hs) hp ⟨betaChi_pos,le_rfl⟩
    hH hK hM hL hc (D := 3*l) le_rfl (Weak.recover_sample hl)
  have hb := hu.trans (mul_le_mul_of_nonneg_left (Face.row h hH hl hm hN hs)
    (Weak.bound_pos _ _ _ _).le)
  have he : Ring.Patch.τ (freeGraph betaChi_pos.le (box N)) S (left l N) =
      fixed (Face.block S) none ((left l N).image some) := tau_eq_fixed ..
  rw [← he, Weak.weight_eq ⟨betaChi_pos,le_rfl⟩ hl, level_eq hν, level_eq hν] at hb
  have ht := magnet_pos hν hl
  rw [← mul_div_assoc,le_div_iff₀ ht]
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hl : 0 < (l:ℝ)) 3)
  linarith only [hb]

theorem Remote.score_le (h : Remote H) (hH : 0 < H) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hL : 16 ≤ L) (hc : H^2 * slidingConstant ≤ L)
    (hν : IsFreeBoundaryState betaChi ν)
    (hl : 1 ≤ l) (hm : 16*l ≤ m) (hN : 3*l ≤ N)
    (hp : Weak.OnPeak (graph m N) (mergedPos l N) (Weak.sample N) none
      ((left l N).image some) betaChi K M L l) :
    score l m N ≤ Weak.bound H K M L * 7^3 * H * (magnet ν m / magnet ν l) :=
  Face.estimate h hH hK hM hL hc hν hl hm hN (Finset.Subset.refl (outside m N)) hp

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
