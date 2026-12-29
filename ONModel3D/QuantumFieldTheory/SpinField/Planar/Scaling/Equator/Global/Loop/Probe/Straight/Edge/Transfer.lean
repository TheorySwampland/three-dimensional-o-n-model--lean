module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Path

/-! The two endpoint costs yield the translated edge estimate with a
variable arm allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {n : ℕ} {M w r t x D : ℝ}


open Leakage (Transfer ArmBound edge labels)

private theorem absorb {A N δ B C D L H y : ℝ} (hA : 1 ≤ A) (hN : 1 ≤ N) (hδ : 0 ≤ δ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hh : 0 < H) (hy : 0 ≤ y) (hL : L ≤ y) (hH : H ≤ y) :
    C * (A*N+δ) * (1+L) + B*N*H + D ≤
      (C+B+D) * (A*N+δ) * (1+y) := by
  have h₁ : N ≤ A*N+δ :=
    (le_mul_of_one_le_left (zero_le_one.trans hN) hA).trans (le_add_of_nonneg_right hδ)
  have h₂ := hN.trans h₁
  have h₃ := zero_le_one.trans h₂
  have he := mul_le_mul_of_nonneg_left (add_le_add_left hL 1)
    (mul_nonneg hC h₃)
  have hf := mul_le_mul (mul_le_mul_of_nonneg_left h₁ hB)
    (hH.trans (le_add_of_nonneg_left zero_le_one)) hh.le
    (mul_nonneg hB h₃)
  have hg := le_mul_of_one_le_right (mul_nonneg hD h₃) (le_add_of_nonneg_right hy : 1 ≤ 1+y)
  linarith only [he,hf,hg,le_mul_of_one_le_right hD h₂]

theorem transfer (hs : StripEntropy S M) (hD : ∀ t, Tube.reading S t ∈ Icc 0 D)
    (hu : Upper S) (hl : Lower S) : Transfer S := by
  intro k
  obtain ⟨B,m,hB,hu'⟩ := hu k
  obtain ⟨C,l,hC,hl'⟩ := hl k
  have hd := (hD 0).1.trans (hD 0).2
  refine ⟨C+B+volume.real (Potential.band k)*D,max 2 (max l m),by positivity,?_⟩
  intro n hn w hw hnw t A δ hA hδ ha
  obtain ⟨hn₂,hm⟩ := max_le_iff.mp hn
  obtain ⟨V,hv,hV,hv',hv'',h₂⟩ := hu' n (le_of_max_le_right hm)
  let L := log ((n:ℝ)*w*(1/12))
  let H := log ((n:ℝ)*w*(1/16))
  have hL : 0 < L := log_pos (by linarith only [hnw])
  have hH : 0 < H := log_pos (by linarith only [hnw])
  have hL' : L ≤ log ((n:ℝ)*w) :=
    log_le_log (by unfold L at hL; positivity) (by linarith only [hnw])
  have hH' : H ≤ log ((n:ℝ)*w) :=
    log_le_log (by positivity) (by linarith only [hnw])
  obtain ⟨U,_,hU,h₁,hi⟩ := hl' n (le_of_max_le_left hm) L hL
  obtain ⟨hi',hi''⟩ := hi t A δ hA hδ fun z hz =>
    ha z ⟨hz.1,hz.2.trans hL'⟩
  obtain ⟨hj',hj''⟩ := translate hv hV hv' hv'' hH t
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [le_div_iff₀' ((by norm_num : (0:ℝ) < 1000).trans_le hnw)]
  exact (window hs hD hn₂ hnw rfl rfl hL hH hU hV h₁ h₂ hi' hj').trans
    ((add_le_add_left (add_le_add hi'' hj'') _).trans
      (absorb hA (one_le_rpow hn' (by norm_num)) hδ hB hC
        (mul_nonneg measureReal_nonneg hd) hH (hL.le.trans hL') hL' hH'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
