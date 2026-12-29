module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh.Duration
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Occupation in units of the actual magnetic lattice. The ratio of
the ambient radius to the observation scale has degree three, independent
of the chosen high odd moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint boxSum)
open Length (in_band)
open Equator.Window.Bridge.Mesh (unit)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Encounter (cube)
open NonGaussian.Relative (clock duration)
open Collision.Fusion (A)

variable {β : Length.Band} {m R : ℕ} {c : ℝ}

theorem price_le
    (hc : 0 < c) {x : Site} (hx : c * A (XY.freeState β) R ≤ twoPoint (XY.freeState β) x)
    {s : ℕ} (hs : 0 < s) (hr : 8*s ≤ R) :
    A (XY.freeState β) (8*s) ≤ c⁻¹ * ((R:ℝ) / s)^3 * twoPoint (XY.freeState β) x := by
  have hR : 0 < R := by omega
  have he : A (XY.freeState β) R ≤ c⁻¹ * twoPoint (XY.freeState β) x := (le_inv_mul_iff₀ hc).mpr hx
  calc
    _ ≤ boxSum (XY.freeState β) R / (s:ℝ)^3 :=
      div_le_div₀ ((Length.Return.Active.band β).boxSum_pos _).le (Length.mono (in_band β.property) hr) (by positivity)
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _)
    _ = ((R:ℝ)/s)^3 * A (XY.freeState β) R := by unfold A; field_simp
    _ ≤ ((R:ℝ)/s)^3 * (c⁻¹ * twoPoint (XY.freeState β) x) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem moment (ht : Current.BoundedTwist)
    (hm : Odd m) (hm' : 24 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : Length.Band) {i R t : ℕ} {Λ S : Finset Site} {o : Site}
      (a b : ↥Λ) (f : Site → ↥Λ), (R:ℝ)*Thermal.m β ≤ 1 → (t:ℝ)*Thermal.m β ≤ 1 → (∀ z ∈ S, (f z).val = z) → S ⊆ cube o (3*2^i) →
      2^i ≤ t → 8 * 2^i ≤ R → b.val-a.val ∈ box (4*R) →
      2 * (2:ℝ)^i ≤ dist a.val b.val →
      (∀ z ∈ S, 2 * (2:ℝ)^i ≤ dist a.val z ∧ 2 * (2:ℝ)^i ≤ dist b.val z) →
      (clock f).power (NonGaussian.Bridge.Occupation.law (freeGraph (in_band β.property).1.le Λ) a b) S m ≤
        C * ((R:ℝ)/2^i)^3 * twoPoint (XY.freeState β) (b.val-a.val) *
          (((S.card:ℝ)/((2:ℝ)^i)^3)^(1/24:ℝ) * unit (XY.freeState β) t)^m := by
  obtain ⟨hb⟩ := Infrared.Aperture.Mark.bounds ht
  obtain ⟨c,hc,he⟩ := Length.Density.magnetic_lower hb.hc hb.density 8
  obtain ⟨D,hD,hd⟩ := duration_bound ht
  have hg : 3 < (3-((11:ℝ)/4+3*(1/24)))*(m:ℝ) := by
    linarith only [show 24 < (m:ℝ) by exact_mod_cast hm']
  obtain ⟨K,hK,hk⟩ := dyadic (ρ := 11/4) (θ := 1/24)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hg
  obtain ⟨W,hW,hw'⟩ := width_bound ht
  refine ⟨K * c * (max D W)^m,by positivity,?_⟩
  intro β i R t Λ S o a b f hmass hw hf hs hi hr hx hab hz
  have hu : 0 < (2:ℕ)^i := by positivity
  let j := Nat.log 2 R
  have hj : 2^j ≤ R := Nat.pow_log_le_self _ (by omega)
  have hj' : R ≤ 2 * 2^j := by
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  have hr' : 8*2^i ≤ 2^j := by
    rw [show 8*2^i = (2:ℕ)^(3+i) by rw [pow_add]; norm_num]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_log_iff_pow_le (by decide)
      (by omega)).mpr (by rw [pow_add]; norm_num; exact hr))
  have ham : (↑(2^j : ℕ):ℝ) * Thermal.m β ≤ 1 := by
    exact Length.window_mono (in_band β.property) hj hmass
  have hx' : b.val-a.val ∈ box (8*2^j) := by
    apply Critical.mem_box_norm.mpr
    exact (Critical.mem_box_norm.mp hx).trans (Nat.cast_le.mpr (by omega))
  have hp₀ := price_le (β := β) (inv_pos.mpr hc)
    ((inv_mul_le_iff₀ hc).mpr (he β j (by simpa using ham) _ hx')) hu hr'
  rw [inv_inv] at hp₀
  have hp := hp₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hj) (Nat.cast_nonneg _)) 3) hc.le)
    ((Length.Return.Active.band β).twoPoint_nonneg _))
  rw [Nat.cast_pow,Nat.cast_two] at hp
  have hh := hk β (i := i) (R := 8*2^i) a b f hf hs (by simp)
    (by push_cast; linarith only [hab]) (fun z h => by
      push_cast
      constructor <;> linarith only [(hz z h).1,(hz z h).2,show 0 < (2:ℝ)^i by positivity])
  have hn := Length.Return.Active.band β
  have hA := hn.A_pos (show 0 < 8*2^i by positivity)
  have hB := hn.twoPoint_nonneg (b.val-a.val)
  have hU' : 0 < duration (XY.freeState β) (11/4) i :=
    mul_pos (by positivity) (hn.width_pos _ _)
  have hU : duration (XY.freeState β) (11/4) i ≤ max D W * unit (XY.freeState β) t := by
    have hu' : 0 < unit (XY.freeState β) t :=
      mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) _) (hn.amplitude_pos _)
    by_cases ht₂ : 2 ≤ t
    · exact (hd β i t ht₂ hi hw).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hu'.le)
    have he : t = 1 := by omega
    have h₀ : i = 0 := by
      by_contra hi'
      have h₂ : (2:ℕ)^1 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    subst t i
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right D W) hu'.le)
    simpa [duration,unit] using (hw' β 0 (by simpa using hw)).2
  let e := ((S.card:ℝ)/((2:ℝ)^i)^3)^(1/24:ℝ)
  have h₀ : 0 ≤ e := by unfold e; positivity
  refine hh.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hp hK.le)
    (pow_le_pow_left₀ (mul_nonneg h₀ hU'.le)
      (mul_le_mul_of_nonneg_left hU h₀) m) (by positivity) (by positivity)).trans_eq ?_)
  unfold e
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh
