module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Shell.Load
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Floor.Stock
import Mathlib.Tactic.Ring

/-! Iteration on the actual XY graph. The output includes the
decomposition at the first cut so that the previous shell can use
the correct reference norm, always before merging the two sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell

open NonGaussian MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Pressure
open Critical.Cut (box_subset)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K k : ℝ}
    {R n : ℕ} {Ω D H : Finset Site} {a b c w v : Site → ℝ}
    {o : ↥Ω} {F G W A E : Reading ↥Ω}

variable {δ : ℝ} {g : ↥Ω → ℝ}

def loss (k : ℝ) := k^2 * (k*k-1)

theorem loss_nonneg (hk : 1 < k) : 0 ≤ loss k :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_lt_mul_of_lt_of_le hk hk.le).le)

private theorem combine {a b c d e : ℝ} (hk : 1 < k) (he : 0 ≤ e)
    (hx : a ≤ k^2*b) (hy : b ≤ loss k ^ n * c * e) (hz : c ≤ (k*k-1)*d) :
    a ≤ loss k ^ (n+1) * d * e := by
  refine hx.trans ((mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (pow_nonneg (loss_nonneg hk) _)) he)) (sq_nonneg _)).trans_eq ?_)
  rw [pow_succ]
  unfold loss
  ring

theorem iterate (o : ↥Ω) (hR : 8 ≤ R) (hk : 1 < k) (hδ : 0 ≤ δ)
    (hs : Stock ν K k δ Ω R n) (hD : D ⊆ Ω) (hu : Ω \ box (R/8) ⊆ D)
    (ha : 0 ≤ a) (hi : ∀ x ∉ box R, a x = 0) (hg : 0 ≤ g)
    (ho : ∀ i : ↥Ω, i.val ∈ box (1024^n*R) → g i = 0) :
    ∃ (t : Site → ℝ) (H : Finset Site) (b : Site → ℝ) (E : Reading ↥Ω),
      Load R n δ t ∧ H ⊆ D ∧ D ∩ box R ⊆ H ∧ 0 ≤ b ∧ (∀ x ∈ box R, b x = 0) ∧
      Ferro E ∧ Supported (beyond Ω R) E ∧ weight o D (a+t) = weight o H (a+b) * E ∧
      ∀ F : Reading ↥Ω, Continuous F → Supported (inside Ω R) F →
        Twist.average (weight o D (a+t)) (F * Spin.probe g)^2 ≤
          loss k ^ n * Twist.average (weight o H (a+b)) (F*F) * Probe.Box.pair 0 g g := by
  induction n generalizing R D a with
  | zero =>
    refine ⟨0,D,0,1,Load.zero R hδ,Finset.Subset.refl _,Finset.inter_subset_left,le_rfl,
      fun _ _ => rfl,ferro_one Ω,fun _ _ _ => rfl,(mul_one _).symm,?_⟩
    intro F hF _
    rw [add_zero,pow_zero,one_mul]
    exact terminal o hD ha hg hF
  | succ n ih =>
    rw [Stock] at hs
    obtain ⟨⟨hr,w,hw,hw'⟩,⟨hs,v,hv,hv'⟩,ht⟩ := hs
    rw [grow_succ] at ho
    have hf : Ω \ box (1024*R/8) ⊆ Ω \ box (8*R) :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (box_subset (by omega))
    obtain ⟨t,H,b,E,hl,hH,hh,hb,hb',hE,he,heq,h⟩ := ih
      (by omega : 8 ≤ 1024*R) ht Finset.sdiff_subset hf (show 0 ≤ v from hv.1.1)
      (hv.large (by omega)) ho
    obtain ⟨Z,hZ,hz,hz'⟩ := extension o hD hR hv hl (a+w)
    refine ⟨w+(v+t),D ∩ box (8*R),w,Z,Load.succ hw hv hw' hv' hl,Finset.inter_subset_left,
      Finset.inter_subset_inter (Finset.Subset.refl _) (box_subset (by omega)),hw.1.1,
      hw.small (by omega),hZ,hz,by rw [← add_assoc,hz'],?_⟩
    intro F hF h₁
    obtain ⟨L,hL,h₂,h₃,h₄⟩ := step hR hk hw hv hr hs hD hu hH hh ha hi hb hb' hE he heq
      hF h₁ (fun i hm => ho i (box_subset (grow _ _) hm))
    rw [← add_assoc]
    exact combine hk (zero_nonneg o g) h₄ (h L hL h₂) h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell
end
