module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Lattice
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The allowed support of the radial measure is closed. A bounded
energy strip meets only finitely many spins. No scalar bound in the
odd or charged channels is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral

open Filter MeasureTheory Set
open Crossing (Sector)
open scoped Topology

def region (g : Sector) (e : ℝ) : Set (ℝ × ℕ) :=
  {x | (x.2 ≠ 0 → (x.2 : ℝ) + 1 ≤ x.1) ∧ (g = .singlet → e ≤ x.1)}

variable {g : Sector} {e : ℝ}

theorem region_closed (g : Sector) (e : ℝ) : IsClosed (region g e) := by
  have hl : Continuous (fun x : ℝ × ℕ => (x.2 : ℝ) + 1) :=
    ((show Continuous (fun n : ℕ => (n:ℝ)) from continuous_of_discreteTopology).comp
      continuous_snd).add continuous_const
  have hc : IsClosed {x : ℝ × ℕ | x.2 ≠ 0 → (x.2 : ℝ) + 1 ≤ x.1} := by
    convert (isClosed_eq continuous_snd (continuous_const (y := (0:ℕ)))).union
      (isClosed_le hl continuous_fst) using 1
    ext x
    simp only [Set.mem_union,Set.mem_ofPred_eq]
    tauto
  have hd : IsClosed {x : ℝ × ℕ | g = .singlet → e ≤ x.1} := by
    by_cases h : g = .singlet
    · simp only [h, true_implies]
      exact isClosed_le continuous_const continuous_fst
    · simp [h]
  exact hc.inter hd

instance (g : Sector) (e : ℝ) : LocallyCompactSpace (region g e) :=
  (region_closed g e).isClosedEmbedding_subtypeVal.locallyCompactSpace

def strip (g : Sector) (e : ℝ) (n : ℕ) : Set (region g e) := {x | |x.val.1| ≤ n}

theorem compact_strip (g : Sector) (e : ℝ) (n : ℕ) : IsCompact (strip g e n) := by
  have h : strip g e n = Subtype.val ⁻¹'
      (Icc (-(n:ℝ)) n ×ˢ Iic n : Set (ℝ × ℕ)) := by
    ext x
    change |x.val.1| ≤ (n:ℝ) ↔
      (-(n:ℝ) ≤ x.val.1 ∧ x.val.1 ≤ n) ∧ x.val.2 ≤ n
    refine ⟨fun hx => ⟨abs_le.mp hx,?_⟩,fun hx => abs_le.mpr hx.1⟩
    by_cases hs : x.val.2 = 0
    · exact hs.trans_le (Nat.zero_le _)
    have h' := x.property.1 hs
    exact_mod_cast (show (x.val.2:ℝ) ≤ (n:ℝ) by linarith only [h',(abs_le.mp hx).2])
  rw [h]
  exact (region_closed g e).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_Icc.prod (finite_Iic n).isCompact)

theorem strip_cover (μ : Measure (region g e)) : AECover μ atTop (strip g e) :=
  ⟨Eventually.of_forall fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop |x.val.1|,
    fun n => (compact_strip g e n).measurableSet⟩

def cut (n : ℕ) (x : region g e) : ℝ := max 0 (min 1 (n + 1 - |x.val.1|))

theorem cut_nonneg (n : ℕ) (x : region g e) : 0 ≤ cut n x := le_max_left _ _

theorem cut_le (n : ℕ) (x : region g e) : cut n x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cut_eq {n : ℕ} {x : region g e} (hx : x ∈ strip g e n) : cut n x = 1 := by
  change |x.val.1| ≤ (n:ℝ) at hx
  rw [cut,min_eq_left (by linarith),max_eq_right zero_le_one]

theorem cut_continuous (n : ℕ) : Continuous (cut (e := e) (g := g) n) := by
  unfold cut
  fun_prop

theorem cut_support (n : ℕ) : HasCompactSupport (cut (e := e) (g := g) n) := by
  refine HasCompactSupport.intro (compact_strip g e (n+1)) fun x hx => ?_
  change ¬ |x.val.1| ≤ ((n+1:ℕ):ℝ) at hx
  push_cast at hx
  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral
end
