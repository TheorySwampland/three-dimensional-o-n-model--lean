module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Result
import Mathlib.Tactic.Positivity

/-! Uniform integral transfer for a family of corrected tapes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Reference
open Recovery.Letter (Word)
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

theorem Radius.ratio {m b L' L M : ℕ} (hr : Radius b L' L) (hm : m ≤ M) :
    Draw.Ratio b m M L' L := by
  rcases hr with h|h
  · exact .inl ⟨h.1,hm,h.2.1⟩
  · exact .inr ⟨h.1,hm,h.2.2⟩

private theorem weaken {x y u v : ℝ} {L : ℕ} (hu : 0 ≤ u) (huv : u ≤ v) (hxy : y ≤ x) :
    u*exp (-(x*L)) ≤ v*exp (-(y*L)) :=
  mul_le_mul huv (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)))) (Real.exp_pos _).le (hu.trans huv)

/-- The admissible local coefficient is chosen before the laws. Both the
initial and repeated transitions can use any common larger coefficient. -/
theorem Settings.transfer (a : Settings) (m : ℕ) :
    ∃ M₀ ≥ (3:ℕ), ∀ M ≥ M₀, ∃ C₀ L₀ : ℕ, ∃ K ≥ (0:ℝ), ∃ c > (0:ℝ),
    ∀ {U V : Type} [Nonempty U] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
      [Nonempty V] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
      {M' : ℕ} {u : Letters U} {F : ∀ k, Word U k → ℝ}
      {v : Letters V} {G : ∀ k, Word V k → ℝ},
      M' ≤ M → Homogeneous u → Homogeneous v → (∀ S x, 0 < entries v S x) →
      Linked a m u F v G → Transfer u F v G (width m) M' M C₀ L₀ K c := by
  obtain ⟨M₀,_,hd⟩ := Draw.draw a.s m a.p a.count a.floor a.guard a.bound
  refine ⟨max 3 M₀,le_max_left _ _,fun M hM => ?_⟩
  obtain ⟨C,_,L₀,_,K,hK,c,hc,ht⟩ := hd M ((le_max_right _ _).trans hM)
  let A := max ((32*(width m:ℝ)+1)^3) (max a.P K)
  have hk : K ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hP : a.P ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA : 0 ≤ A := zero_le_one.trans (hK.trans hk)
  have he := lt_min a.rate hc
  refine ⟨max M (max C a.core),max 16 (max L₀ a.start),21*A^3,by positivity,
    min a.d c/2,half_pos he,?_⟩
  intro U V _ _ _ _ _ _ _ _ M' u F v G hm hu hv hv' h L L' R hl hr hw η hη
  have hw' (r : ℕ) (h : r ≤ max M (max C a.core)) : r*L^4 ≤ R :=
    (Nat.mul_le_mul_right (L^4) h).trans hw
  obtain ⟨Ω,Θ,X,E,iΩ,iΘ,iX,J,W,l,b,H,ε,hl₁,hl₂,hW,hg,hJ,hH,hε⟩ :=
    h L L' R (by omega) hr (hw' _ (by omega))
  obtain ⟨T,ha,hT⟩ := ht (by omega : L₀ ≤ L) (hw' C (by omega)) hl₁ hl₂ (hr.ratio hm) hW hg
  have hP₀ : 0 ≤ a.P := hH.1.trans hH.2
  have hP' : a.P ≤ A*(1+(R:ℝ))^3 :=
    hP.trans (le_mul_of_one_le_right hA (one_le_pow₀ (by simp)))
  have hk' : K*(1+(R:ℝ))^3 ≤ A*(1+(R:ℝ))^3 := mul_le_mul_of_nonneg_right hk (by positivity)
  have hk₀ : 0 ≤ K := zero_le_one.trans hK
  exact from_joint (A := A) hr (by omega) (by omega) hm (hw' M (by omega)) (le_max_left _ _)
    he hu hv hv' hW.exact hJ ha hT ⟨hH.1,hH.2.trans hP'⟩
    ⟨hε.1,hε.2.trans (weaken hP₀ hP' (min_le_left _ _))⟩ ⟨by positivity,hk'⟩
    ⟨by positivity,weaken (by positivity) hk' (min_le_right _ _)⟩ hη

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
