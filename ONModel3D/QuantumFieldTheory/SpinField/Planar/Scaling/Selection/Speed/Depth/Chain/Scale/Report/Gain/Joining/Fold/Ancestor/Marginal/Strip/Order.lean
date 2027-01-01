module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Strip.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Trim.Physical
import Mathlib.Tactic.Positivity

/-! Restore the full amplitude after localization, discarding the exterior prediction at every distant block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Strip

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update (Layers)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

variable {A I : Type} {m N n s r d k : ℕ} {u : Site} {M D B c δ : ℝ}

open Filter MeasureTheory NonGaussian
open Update.Ring (input Step)
open Node (sprout active charge)
open StatisticalMechanics (move)
local notation "Ω" => SpinConfiguration 2

theorem away_crop (h : StatisticalMechanics.move u (box s) ⊆ box N) (hu : u ∉ box (N/2))
    (hs : 4*s ≤ N) (f : Word A s → ℝ) : Away (f ∘ crop h) := by
  intro x y he
  refine congrArg f (funext fun i => he (atSite h i) ?_)
  exact Finset.disjoint_left.mp (Node.outside hu hs) ((StatisticalMechanics.mem_move _ _).mpr i.property)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {q z : Letters A} (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

theorem gone (H : Layers A) (ha : ¬(active m N u).Nonempty) :
    charge hc hq N d u H = 0 := by
  have he : sprout m N u H = 0 := by
    funext x
    rw [Node.sprout_active,not_nonempty_iff_eq_empty.mp ha,sum_empty]
    rfl
  rw [Node.charge,he,map_zero,smul_zero]

variable [Nonempty A]

theorem order {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    (m d k : ℕ) (hk : 0 < k) (hd : 0 < δ) :
    ∃ c > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
        {H : Layers A} {D : ℝ},
        Step ν hc q z (display hν).choose → 0 < D → Decays q (input d k) δ D H →
        ∀ {N : ℕ} {u : Site}, 8*s ≤ N → N ≤ 16*s → u ∈ box N →
        Discard (table z hz (box N)) k (D^(d+1)*exp (-(c*s))) (loss hc hq N s d u H) := by
  obtain ⟨c,hc',hr⟩ := Trim.physical hν m d k hk hd 1
  refine ⟨c,hc',?_⟩
  filter_upwards [hr,eventually_ge_atTop 1] with s ht hs A _ _ _ _ q z K hi hp hz H D h hD hf N u h₁ h₂ hu
  let V := D⁻¹ • H
  have hv : Decays q (input d k) δ 1 V := by
    simpa only [abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne'] using hf.scale D⁻¹
  have he : H = D • V := (smul_inv_smul₀ hD.ne' H).symm
  rw [he,scale]
  nth_rw 1 [← abs_of_pos (pow_pos hD (d+1))]
  refine Discard.smul (p := table z hz (box N)) (f := loss hi hp N s d u V)
    (M := exp (-(c*s))) (k := k) ?_ (D^(d+1))
  change Discard _ _ _ (charge hi hp N d u V - halfway s u (Update.potential hi hp s d V))
  by_cases hu' : u ∈ box (N/2)
  · have h₀ := move_inside hu' (by omega : N/2+s ≤ N)
    rw [halfway_eq hu' h₀,← Trim.window_inner hp hi V d hu' h₁ (by omega)]
    exact Discard.of_moment (ht hi hp hz h hv (by omega) h₂ hu h₀)
  rw [halfway_zero hu',sub_zero]
  by_cases ha : (active m N u).Nonempty
  · have h₀ := Node.active_room ha h₁ (by omega)
    exact ⟨_,away_crop h₀ hu' (by omega) (Trim.window hi hp V d N s u),ht hi hp hz h hv (by omega) h₂ hu h₀⟩
  rw [gone hi hp V ha]
  exact Discard.of_away (fun _ _ _ => rfl) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Strip
end
