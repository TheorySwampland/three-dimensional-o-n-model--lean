module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A source outside a ball changes the reading at the centre by an
arbitrary power of the radius, times the zero-field energy of the added
source. The field inside the ball has a fixed lower bound and every
width up to the radius carries a good annulus. The sensor enters by its
lattice mass only, so it may be a single site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh)
open Scaling.Thermal.Dose (arm)
open Collision (Window)
open Sphere
open Sphere.Probe (transverse mean sum_window lattice_response zero_window)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}

theorem transverse_nonneg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (t : ℝ)
    {b : RealTest} (hb : Window b) : 0 ≤ transverse (actual ν S t) 0 b b := by
  refine ge_of_tendsto (Probe.Box.pair_limit hν hS (fieldUnit ν t) (mesh (width t))
    zero_window hb hb) (.of_forall fun Ω => ?_)
  rw [Probe.Box.pair_eq]
  have hn := Probe.Box.weights_nonneg (fieldUnit ν t) (mesh (width t)) Ω hb
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hn i) (hn j)) (Current.Twist.transverse_nonneg _ _ _)

/-- The level of the pressure comparison depends on the power only. -/
theorem cut (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {K δ : ℝ}, 0 < K → 0 < δ → ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧ ∃ N₀ : ℕ,
      ∀ {t r : ℝ} {a b f : RealTest} {A : ℝ}, N₀ ≤ width t → r₀ ≤ r → Clear ν ε K (width t) r →
      Window a → Window b → Window f → (∀ x, 1 < ‖x‖ → f x = 0) → Count t f A →
      (∀ x, ‖x‖ ≤ r → δ ≤ a x) → (∀ x, ‖x‖ ≤ r → b x = 0) →
      mean (actual ν S t) (a+b) f - mean (actual ν S t) a f ∈
        Icc 0 (C/r^m * A * √(transverse (actual ν S t) 0 b b)) := by
  obtain ⟨ε,hε,hchoose⟩ := Sphere.Barrier.Power.choose m
  obtain ⟨L,hL,hg⟩ := grid hν
  obtain ⟨D,hD,M,harm⟩ := arm_bound hν
  have hL' := zero_lt_one.trans_le hL
  refine ⟨ε,hε,fun {K δ} hK hδ => ?_⟩
  obtain ⟨q,hq⟩ := exists_nat_ge (max 3 (K*L/δ))
  have hq₃ : 3 ≤ q := by exact_mod_cast (le_max_left (3:ℝ) (K*L/δ)).trans hq
  have hq' : K*L ≤ q*δ := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hq)
  obtain ⟨C,hC,hc⟩ := hchoose q (by omega)
  refine ⟨C*D,q,by positivity,by exact_mod_cast (show 1 ≤ q by omega),max M 8,?_⟩
  intro t r a b f A hN hr hcl ha hb hf hi hA h₁ h₂
  obtain ⟨hN₁,hN₂⟩ := max_le_iff.mp hN
  let z := fieldUnit ν t
  let N := width t
  let T := transverse (actual ν S t) 0 b b
  have hT : 0 ≤ T := transverse_nonneg hν hS t hb
  have hr' : 0 < r := (Nat.cast_pos.mpr (by omega : 0 < q)).trans_le hr
  obtain ⟨n,hn,hloss⟩ := hc r hr
  obtain ⟨hlow,hup,-⟩ := lattice_response hν hS z (mesh N) ha hb hf
  refine ⟨hlow,hup.trans ?_⟩
  have hceil (s : ℕ) (hs : q*N ≤ s) : K / Report.unit ν s ≤ δ * Report.scale z N := by
    refine ceiling_le hν (width_pos t) hK (by omega) ?_ hs
    calc
      _ ≤ K * (L * Report.scale z N) := mul_le_mul_of_nonneg_left (hg t).1 hK.le
      _ = K*L * Report.scale z N := by ring
      _ ≤ q*δ * Report.scale z N := mul_le_mul_of_nonneg_right hq' (Report.scale_pos z N).le
      _ = _ := by ring
  have hs := screen hν hS z hN₂ hq₃ hδ hε
    (fun s h h' => hcl s h (h'.trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)))) hceil
    (sum_window ha hb) hf hb hi (hA z)
    (fun x hx => (h₁ x (hx.trans hn)).trans (le_add_of_nonneg_right (hb.2 x)))
    (fun x hx => h₂ x (hx.trans hn))
  have hA₀ : 0 ≤ A := by
    have h := hA z {0}
    have hp : 0 ≤ A * (z (mesh N)).val :=
      (Finset.sum_nonneg fun i _ => Probe.Box.weights_nonneg z (mesh N) {0} hf i).trans h
    exact nonneg_of_mul_nonneg_left hp (z (mesh N)).property
  have ha₀ : 0 ≤ arm betaChi (box N) 0 := (abs_nonneg _).trans (wall_le N 0 (fun _ => XY.axis))
  have hcost : arm betaChi (box N) 0 * (A * (z (mesh N)).val) ≤ D*A := by
    calc
      _ = arm betaChi (box N) 0 * (amp ν t)⁻¹ * A := by change _ * (A*(amp ν t)⁻¹) = _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (harm t hN₁) hA₀
  have hz : 0 ≤ arm betaChi (box N) 0 * (A * (z (mesh N)).val) :=
    mul_nonneg ha₀ (mul_nonneg hA₀ (z (mesh N)).property.le)
  refine abs_le_of_sq_le_sq' (a := transverse (law ν S z (mesh N)) (a+b) f b) ?_ (by positivity) |>.2
  refine hs.trans ?_
  calc
    _ ≤ (C/r^m)^2 * (D*A)^2 * T := mul_le_mul_of_nonneg_right
      (mul_le_mul hloss (pow_le_pow_left₀ hz hcost 2) (sq_nonneg _) (sq_nonneg _)) hT
    _ = (C*D/r^m*A*√T)^2 := by
      rw [mul_pow _ (√T),sq_sqrt hT]
      ring

/-- The central reading stays bounded for any source bounded on the ball of radius eight. -/
theorem upper_reading (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {t : ℝ} {a f : RealTest} {A : ℝ}, N₀ ≤ width t →
      Window a → Window f → (∀ x, ‖x‖ ≤ 8 → a x ≤ B) → (∀ x, 1 < ‖x‖ → f x = 0) → Count t f A →
      mean (actual ν S t) a f ≤ C*A := by
  obtain ⟨L,hL,hg⟩ := grid hν
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨C,hC,h⟩ := upper hν hS hB hL'
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨C*L,by positivity,M,?_⟩
  intro t a f A ht ha hf hab hi hA
  let z := fieldUnit ν t
  have hA₀ : 0 ≤ A := by
    have hp : 0 ≤ A * (z (mesh (width t))).val := (Finset.sum_nonneg fun i _ =>
      Probe.Box.weights_nonneg z (mesh (width t)) {0} hf i).trans (hA z {0})
    exact nonneg_of_mul_nonneg_left hp (z (mesh (width t))).property
  refine (hM _ ht z (hg t).2.1 ha hf hab hi (hA z)).trans ?_
  calc
    _ = C*A*(Report.unit ν (width t)/(width t : ℝ)^3 * (amp ν t)⁻¹) := by
      change _ * (A*(amp ν t)⁻¹) = _; ring
    _ ≤ C*A*L := mul_le_mul_of_nonneg_left (hg t).2.2 (mul_nonneg hC.le hA₀)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
