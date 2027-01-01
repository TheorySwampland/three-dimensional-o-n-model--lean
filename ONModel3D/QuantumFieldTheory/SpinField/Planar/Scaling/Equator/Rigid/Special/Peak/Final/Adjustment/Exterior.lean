module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Adjustment.Source

/-! The displacement of the cutoff acts through a point
covariance outside the hole. All central terms are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Insertion
open Source.Lattice (Window)
open Equator.Quiet.Profile (codim gain)
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_zero cut_one cut_compact)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Adjustment

variable {F : Frame} {A : Observable} {u : ℝ} {c : Point 2} {W L a : Point 2 → ℝ} {w : Window}

variable {f g : ℝ → Point 2 → ℝ}

def probe (F : Frame) (u : ℝ) (A : Observable) (W L a : Point 2 → ℝ) :=
  let f := F.source W L
  Cross.first F u A f (driveTest F f L a)

def effect (F : Frame) (u : ℝ) (A : Observable) (W L a : Point 2 → ℝ) (y : Point 2) :=
  let p := fun r : ℝ => F.source W (L+r • a)
  Cross.remote F p (fun r => Cross.center F u A (p r)) y

theorem exterior (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hB : IsBoundedObservable A)
    (h : Curve f g) (hL : Continuous L) (ha : Continuous a)
    {t C : ℝ} (hz : ∀ y, F.source (g t) L y * cut u y = 0)
    (hn : ∀ y, F.source (g t) L y ≠ 0 → a y = 0)
    (hc : ∀ y, F.source (g t) L y ≠ 0 → |effect F u A (f t) L a y| ≤ C) :
    ∃ v, HasDerivAt (fun r => probe F u A (f r) L a) v t ∧
      |v| ≤ (∫ y, |F.source (g t) L y|)*C := by
  have hm := magnetic h hν hL
  have hd := perturb hm hν hL ha
  have hk : HasCompactSupport (f t) := by
    obtain ⟨K,hK,hk⟩ := h.compact
    exact HasCompactSupport.of_support_subset_isCompact hK fun y hy =>
      by_contra fun he => hy (hk t y he).1
  have hp := source_curve hν (h.continuous_value t) hk hL ha
  have ht := Cross.center_tangent hρ hA hB hp u
  have hb := (hm.integrated t).2
  obtain ⟨v,hv,hl⟩ := Cross.outside_estimate hρ hp ht (hm.continuous_slope t).measurable hb hc
  refine ⟨v,Cross.switch hρ hA hB hm hd hp (fixed_slope hm t) u t ?_ ?_ rfl ?_ ?_,hl⟩
  · simp only [zero_smul,add_zero]
  · simp only [zero_smul,add_zero]
  · exact (no_overlap F hn).symm
  exact hv.congr_of_eventuallyEq (.of_forall fun r => (prepared hρ hA hB hp u r).away hb hz)

end Adjustment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
