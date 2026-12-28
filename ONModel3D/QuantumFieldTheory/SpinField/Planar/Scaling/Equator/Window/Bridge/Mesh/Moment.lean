module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Unit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Occupation in units of the actual magnetic lattice. The ratio of
the ambient radius to the observation scale has degree three, independent
of the chosen high odd moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi twoPoint boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos boxSum_mono twoPoint_nonneg)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Encounter (cube)
open NonGaussian.Relative (clock duration)
open Collision.Fusion (A)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m R : ℕ} {c : ℝ}

theorem price_le (hν : IsFreeBoundaryState betaChi ν)
    (hc : 0 < c) {x : Site} (hx : c * A ν R ≤ twoPoint ν x)
    {s : ℕ} (hs : 0 < s) (hr : 8*s ≤ R) :
    A ν (8*s) ≤ c⁻¹ * ((R:ℝ) / s)^3 * twoPoint ν x := by
  have hR : 0 < R := by omega
  have he : A ν R ≤ c⁻¹ * twoPoint ν x := (le_inv_mul_iff₀ hc).mpr hx
  calc
    _ ≤ boxSum ν R / (s:ℝ)^3 :=
      div_le_div₀ (boxSum_pos hν _).le (boxSum_mono hν hr) (by positivity)
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _)
    _ = ((R:ℝ)/s)^3 * A ν R := by unfold A; field_simp
    _ ≤ ((R:ℝ)/s)^3 * (c⁻¹ * twoPoint ν x) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem moment (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hm : Odd m) (hm' : 24 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {i R t : ℕ} {Λ S : Finset Site} {o : Site}
      (a b : ↥Λ) (f : Site → ↥Λ), (∀ z ∈ S, (f z).val = z) → S ⊆ cube o (3*2^i) →
      2^i ≤ t → 8 * 2^i ≤ R → b.val-a.val ∈ box (4*R) →
      2 * (2:ℝ)^i ≤ dist a.val b.val →
      (∀ z ∈ S, 2 * (2:ℝ)^i ≤ dist a.val z ∧ 2 * (2:ℝ)^i ≤ dist b.val z) →
      (clock f).power (NonGaussian.Bridge.Occupation.law (freeGraph betaChi_pos.le Λ) a b) S m ≤
        C * ((R:ℝ)/2^i)^3 * twoPoint ν (b.val-a.val) *
          (((S.card:ℝ)/((2:ℝ)^i)^3)^(1/24:ℝ) * unit ν t)^m := by
  obtain ⟨c,hc,he⟩ := endpoint hν ht
  obtain ⟨D,hD,hd⟩ := duration_bound hν ht
  have hg : 3 < (3-((11:ℝ)/4+3*(1/24)))*(m:ℝ) := by
    linarith only [show 24 < (m:ℝ) by exact_mod_cast hm']
  obtain ⟨K,hK,hk⟩ := dyadic hν (ρ := 11/4) (θ := 1/24)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hg
  refine ⟨K * c⁻¹ * D^m,by positivity,?_⟩
  intro i R t Λ S o a b f hf hs hi hr hx hab hz
  have hu : 0 < (2:ℕ)^i := by positivity
  have hp := price_le hν hc (he R (by omega) _ hx) hu hr
  rw [Nat.cast_pow,Nat.cast_two] at hp
  have hh := hk (i := i) (R := 8*2^i) a b f hf hs (by simp)
    (by push_cast; linarith only [hab]) (fun z h => by
      push_cast
      constructor <;> linarith only [(hz z h).1,(hz z h).2,show 0 < (2:ℝ)^i by positivity])
  have hA := Collision.Fusion.Estimate.A_pos hν (show 0 < 8*2^i by positivity)
  have hB := twoPoint_nonneg hν (b.val-a.val)
  have hU := NonGaussian.Relative.duration_pos hν (11/4) i
  let e := ((S.card:ℝ)/((2:ℝ)^i)^3)^(1/24:ℝ)
  have h₀ : 0 ≤ e := by unfold e; positivity
  refine hh.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hp hK.le)
    (pow_le_pow_left₀ (mul_nonneg h₀ hU.le)
      (mul_le_mul_of_nonneg_left (hd i t hi) h₀) m) (by positivity) (by positivity)).trans_eq ?_)
  unfold e
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
