module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Hole.Factor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The angular width cancels in a concentric comparison between
a local column and the surviving ancestors of a terminal word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Filter MeasureTheory Reference
open Recovery.Layer.Band
open Recovery.Letter (Sensor Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N M L k : ℕ} {K : Channel (width r) A} {q p : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Sensor A 0 L}

open NonGaussian
open Stress.Fixed.Gap.Report (Test)

private theorem gap {b : ℕ} (hb : 3 ≤ b) (hk : 4 ≤ k) : 4*2^k ≤ b^k := by
  induction k, hk using Nat.le_induction with
  | base => exact (by decide : 4*2^4 ≤ 3^4).trans (Nat.pow_le_pow_left hb _)
  | succ k _ ih =>
    rw [pow_succ,pow_succ,← mul_assoc]
    exact Nat.mul_le_mul ih (by omega)

private theorem room {b : ℕ} (hb : 3 ≤ b) (ht : 10*(N+1) ≤ 2^k) (L : ℕ) :
    (N:ℝ) < (b:ℝ)^k/2 ∧
      ((width L * 2^k:ℕ):ℝ) + L < (width L:ℝ) * ((b:ℝ)^k/2) := by
  have hk : 4 ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 3 by omega)
    omega
  have h₀ : (10:ℝ)*(N+1) ≤ 2^k := by exact_mod_cast ht
  have h₁ : 4*(2:ℝ)^k ≤ (b:ℝ)^k := by exact_mod_cast gap hb hk
  have h₂ := Nat.cast_nonneg (α := ℝ) N
  have hL : (L:ℝ) < width L := by exact_mod_cast (show L < width L by unfold width; omega)
  refine ⟨by linarith,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine (add_lt_add_of_le_of_lt le_rfl hL).trans_le ?_
  rw [← mul_add_one]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private theorem short {C : ℝ} (hC : 4 ≤ C) (ht : ¬10*(N+1) ≤ 2^k) :
    1 ≤ C * Real.sqrt (((N:ℝ)+1)/2^k) := by
  have hp : 0 < (2:ℝ)^k := by positivity
  have hu : (2:ℝ)^k < 10*((N:ℝ)+1) := by exact_mod_cast lt_of_not_ge ht
  have hs : (1/4:ℝ) ≤ Real.sqrt (((N:ℝ)+1)/2^k) :=
    Real.le_sqrt_of_sq_le ((le_div_iff₀ hp).mpr (by linarith only [hu,hp]))
  exact (by norm_num : (1:ℝ) ≤ 4*(1/4:ℝ)).trans
    (mul_le_mul hC hs (by norm_num) (by linarith only [hC]))

theorem correlation (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℕ in atTop, ∀ {A : Type} [Fintype A] [MeasurableSpace A]
      [MeasurableSingletonClass A] {q : Letters A} (P : Sensor A 0 L),
      (∀ m (w : Word A m), P.mass ν w = entries q (box m) w) →
      ∀ {b k N M : ℕ} (h : N ≤ M) (f : Word A N → ℝ) (u : Word A M → ℝ) {B D : ℝ},
      3 ≤ b → 0 ≤ B → 0 ≤ D → (∀ w, |f w| ≤ B) → (∀ w, |u w| ≤ D) →
      Meet.Mixing.mean q (box N) f = 0 →
      (∀ w z, (∀ j, (b:ℝ)^k/2 ≤ ‖j.val‖ → w j = z j) → u w = u z) →
      |Meet.Mixing.mean q (box M) (fun w => f (Tree.extract h w) * u w)| ≤
        C * Real.sqrt (((N:ℝ)+1)/2^k) * B * D := by
  obtain ⟨C,hC,hcov⟩ := covariance hν
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hcov
  refine ⟨max C 4,hC.trans_le (le_max_left ..),?_⟩
  filter_upwards [eventually_ge_atTop L₀] with L hL A _ _ _ q P ha b k N M h f u B D
    hb hB hD hf hu hz hr
  rw [← panel ha]
  by_cases ht : 10*(N+1) ≤ 2^k
  · obtain ⟨hne,hsep⟩ := room hb ht L
    let X := fun σ => (P.array M σ).mean (fun w => f (Tree.extract h w))
    let Y := fun σ => (P.array M σ).mean u
    have hzero : (∫ σ, X σ ∂ν.toMeasure) = 0 := (enlarged ha h f).trans hz
    have hsize : Tree.combine N L ≤ width L * (N+1) := by
      rw [Tree.combine,Nat.mul_succ,mul_comm N]
      exact add_le_add le_rfl (by unfold width; omega)
    have hbox := hL₀ (width L * (N+1))
      (hL.trans ((Nat.le_add_left _ _).trans hsize)) (width L * 2^k)
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ ht) X Y B D hD
      (measurable_panel P _) (fun σ => (P.array M σ).abs_mean_bound (fun _ => hf _))
      ((near_support P h f).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hsize)))
      (measurable_panel P _) (fun σ => (P.array M σ).abs_mean_bound hu)
      (remote_support P hsep u hr)
    have hw : (width L:ℝ) ≠ 0 := (Nat.cast_pos.mpr (width_pos _)).ne'
    simp only [hzero,sub_zero,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat,mul_div_mul_left _ _ hw] at hbox
    simp_rw [factor P _ h hne f u hr]
    exact hbox.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) hB) hD)
  have hx : Test (fun σ => (P.array M σ).mean (fun w => f (Tree.extract h w) * u w)) (B*D) :=
    ⟨measurable_panel P _,fun σ => (P.array M σ).abs_mean_bound fun w => by
      rw [abs_mul]; exact mul_le_mul (hf _) (hu _) (abs_nonneg _) hB⟩
  refine (hx.mean ν.toMeasure).trans ?_
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hB (short (le_max_right C 4) ht)) hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
