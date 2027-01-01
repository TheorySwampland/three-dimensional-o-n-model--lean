module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Outer.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A distant invariant scalar in a field vanishing throughout its
macroscopic opening receives the strict even gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)

variable {F : Frame} {f : Point 2 → ℝ} {z : Site} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {B M J L P k w R p C : ℝ}

theorem outer (hν : IsFreeBoundaryState betaChi ν) :
    ∃ p ∈ Ioc (1:ℝ) (9/8), ∃ C ≥ (1:ℝ), ∃ R₀ ≥ C, Outer.Estimate ν p C R₀ := by
  obtain ⟨p,hp,C,hC,r₀,hr,h⟩ := central hν
  obtain ⟨A,ha⟩ := Price.rate
  obtain ⟨D,N,hd⟩ := Shield.packing ν
  have hc : 1 ≤ C := by linarith only [hC]
  let U := Outer.factor A D C+C
  have hf : C ≤ U := le_add_of_nonneg_left
    (Outer.factor_pos ha.pos hd.pos (zero_lt_one.trans_le hc)).le
  let R₀ := max (max r₀ U) (max (10^8) ((N:ℝ)*10^5))
  have h₁ : r₀ ≤ R₀ := le_max_of_le_left (le_max_left ..)
  have h₂ : U ≤ R₀ := le_max_of_le_left (le_max_right ..)
  have h₃ : 10^8 ≤ R₀ := le_max_of_le_right (le_max_left ..)
  have h₄ : (N:ℝ)*10^5 ≤ R₀ := le_max_of_le_right (le_max_right ..)
  refine ⟨p,hp,U,hc.trans hf,R₀,h₂,?_⟩
  intro F hF hρ ht z R hR f X Y B M J L P hW
  have he : N ≤ Center.pin F := by
    have hu : (N:ℝ) ≤ exp F.t / 10^5 := by linarith only [h₄.trans ht]
    exact Nat.cast_le (α := ℝ) |>.mp (hu.trans (Nat.le_ceil _))
  have hν' : IsFreeBoundaryState betaChi F.ν := by rwa [hF]
  have hg : 10^6 ≤ exp F.t := (by norm_num : (10:ℝ)^6 ≤ 10^8).trans (h₃.trans ht)
  have hi : Outer.Placement F R z := ⟨hρ,hg,h₃.trans hR,rfl⟩
  exact Outer.combined hW hi ha hd he hν' hc (hr.trans (h₁.trans hR)) hp.2
    (h hF hρ (h₁.trans ht) z (h₁.trans hR) (hW.center hν' hg hρ) hW.distant)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
