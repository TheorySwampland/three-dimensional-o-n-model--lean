module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Jump

/-! The displacement radius enters the mirror estimate linearly
per difference. At the initial free wall the triangle inequality
gives a bound independent of the displacement length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Stress.Fixed.Shell.Slide (bounded_shift)
open Stress.Fixed.Construction (prediction_sub_le_of_integrable)
open Stress.Fixed.Construction.Displacement (InBox differences differences_half stepCost
  stepCost_pos shift_le mirror_antitone add_mem origin_mem)
open Stress.Fixed.Construction.WallGate (cost_inner)
open QFTInfra.LatticeMaximalCorrelation (incr shift_zero shift_shift shift_incr)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveReading
open NonGaussian.Threshold (free_at_chi)

variable {X : Observable} {a r w h n : ℕ} {I : List Site}

theorem jumps_mirror (hX : InBox (freeState betaChi) a X)
    (hw : ∀ u ∈ I, u ∈ box w) (hi : I.length = n)
    (hh : 4*(a+n+n*w) ≤ h) (hp : 0 < h) :
    mirror (freeState betaChi) (jumps I X) h ≤
      (24*stepCost*n*w/h)^n * mirror (freeState betaChi) X (h/4) := by
  let s := h - n*w
  have hs : 0 < s := by unfold s; omega
  have ht : (h:ℝ) ≤ 2 * (s:ℝ) := by exact_mod_cast (show h ≤ 2*s by unfold s; omega)
  have hk := stepCost_pos
  have hn := mirror_nonneg (freeState betaChi) X (h/4)
  have hg (J : List (Fin 3)) (hj : J.length = n) (z : Site) (hz : z ∈ box (n*w)) :
      mirror (freeState betaChi) (moveReading z (differences J X)) h ≤
        (8*stepCost*n/h)^n * mirror (freeState betaChi) X (h/4) := by
    refine (shift_le free_at_chi (hX.differences free_at_chi J)
      (h := s) (by unfold s; omega) (by unfold s; omega) hz).trans ?_
    have he := differences_half free_at_chi hX J (s := s)
      (by unfold s; omega) (by unfold s; omega)
    rw [hj] at he
    refine he.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _)
      (mirror_antitone free_at_chi hX (by omega) (by unfold s; omega))
      (mirror_nonneg ..) (by positivity))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*stepCost*n)).trans_eq (by ring)
  have hs' := jumps_path hX hw (by omega : a+n+n*w ≤ h) (by positivity) hg
    (origin_mem 0) (by rw [hi,zero_add]) [] (by simp [hi])
  rw [shift_zero,differences,hi] at hs'
  refine hs'.trans_eq ?_
  rw [← mul_assoc,← mul_pow]
  congr 2
  ring

theorem jumps_seed (ht : Current.BoundedTwist) :
    ∃ K > (0:ℝ), ∀ {a w r : ℕ} {X : Observable}, 2 ≤ a → IsBoundedObservable X →
      DependsOn X (box a : Set Site) → ∀ I : List Site,
        (∀ u ∈ I, u ∈ box w) → I.length*w+4*a < r →
        prediction (jumps I X) r ≤ 2^I.length * (K * prediction X a) := by
  obtain ⟨K,hK,hc⟩ := cost_inner ht
  refine ⟨K,hK,?_⟩
  intro a w r X ha hX hx I hw hI
  have hu (J : List Site) (hj : ∀ u ∈ J, u ∈ box w) {l : ℕ} {u : Site} (hu : u ∈ box l)
      (hl : l + J.length*w + 4*a < r) :
      prediction (moveReading u (jumps J X)) r ≤ 2^J.length * (K * prediction X a) := by
    induction J generalizing l u with
    | nil =>
      rw [List.length_nil,pow_zero,one_mul,jumps]
      exact one_copy hK (hc _ ha) (by omega) hX hx hu (by simpa using hl)
    | cons v J ih =>
      have hv := hj v List.mem_cons_self
      have hh : ∀ z ∈ J, z ∈ box w := fun z hz => hj z (List.mem_cons_of_mem _ hz)
      rw [List.length_cons,Nat.add_mul,one_mul] at hl
      have hb := jumps_bounded hX J
      rw [jumps,shift_incr]
      change prediction (moveReading v (moveReading u (jumps J X)) - moveReading u (jumps J X)) r ≤ _
      rw [shift_shift]
      have h₁ := bounded_shift hb (v+u)
      have h₂ := bounded_shift hb u
      refine (prediction_sub_le_of_integrable (by omega) h₁.1 h₂.1
        (h₁.integrable _) (h₂.integrable _)).trans ?_
      refine (add_le_add (ih hh (add_mem hv hu) (by omega)) (ih hh hu (by omega))).trans_eq ?_
      rw [List.length_cons,pow_succ]
      ring
  simpa only [shift_zero] using hu I hw (origin_mem 0) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
