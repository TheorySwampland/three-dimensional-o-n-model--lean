module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Slope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Convert the secant estimate to an affine approximation and join
it to the upper curvature bound with a common coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Raw.Radial (Data)
open Peak (Sample)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {O : Set (FieldLaw 2)}
    {C K ε κ N ξ B J D E Y Z k V γ δ C₀ : ℝ} {m : ℕ} {z : Sample}

theorem raw_of_bands {x z e : ℝ} {f : ℝ → ℝ} (hC : 1 ≤ C) (hV : 0 < V)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (he : 0 ≤ e) (hf : Measurable f)
    (h : ∀ σ ∈ Icc (exp (-x)) 1, ∀ τ ∈ Icc (exp (-x)) σ, σ/2 ≤ τ →
      |f σ/σ-f τ/τ| ≤ V*z*σ^(3/4:ℝ))
    (g : ∀ σ ∈ Icc (1:ℝ) (exp x), |f σ| ≤ C*(z*σ^(1/2:ℝ))) :
    Peak.Curvature.Raw (100*max V C) x z e f := by
  have ha : exp (-x) ∈ Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
  have hi := g 1 ⟨le_rfl,one_le_exp hx⟩
  rw [one_rpow,mul_one] at hi
  have hd := zero_le_one.trans (hC.trans (le_max_right V C))
  obtain ⟨b,hb,h₁⟩ := slope (f := f) hd hz ha
    (hi.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hz))
    (fun σ hσ τ hτ hl => (h σ hσ τ hτ hl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hz)
        (rpow_nonneg ((exp_pos _).le.trans hσ.1) _)))
  refine ⟨hf,⟨0,b,by rw [abs_zero]; positivity,hb,?_⟩,?_⟩
  · intro σ hσ
    rw [zero_add]
    exact (h₁ σ hσ).trans (by rw [mul_add,← mul_assoc]; exact le_add_of_nonneg_right (by positivity))
  intro σ hσ
  have hp := one_pos.trans_le hσ.1
  have hc : C ≤ 100*max V C :=
    (le_max_right ..).trans (le_mul_of_one_le_left hd (by norm_num))
  exact (g σ hσ).trans (mul_le_mul hc (le_add_of_nonneg_right he) (by positivity)
    (by positivity))

theorem section_measurable {g : ℝ → ℝ → ℝ} (hg : Measurable (Function.uncurry g))
    (t : ℝ) : Measurable (g t) := by
  have he : Measurable (fun v : ℝ => (t,v)) := measurable_const.prodMk measurable_id
  exact hg.comp he

theorem finish_visit (hδ : δ ≤ 1) (hr : s.Room r δ C₀) (hz : s.Valid z)
    (ht : s.threshold ≤ z.depth) (t : ℝ) (hC : 1 ≤ C) (hV : 0 < V)
    (hg : 0 < γ)
    (h₁ : ∀ σ ∈ Icc (exp (-(γ*s.depth z.L z.R z.j))) 1,
      ∀ τ ∈ Icc (exp (-(γ*s.depth z.L z.R z.j))) σ, σ/2 ≤ τ →
      |s.diff r z.L z.R z.j t σ/σ - s.diff r z.L z.R z.j t τ/τ| ≤ V*s.size z^2*σ^(3/4:ℝ))
    (h₂ : ∀ σ ∈ Icc 1 (exp (γ*s.depth z.L z.R z.j)), |s.diff r z.L z.R z.j t σ| ≤
      C*(s.size z^2*σ^(1/2:ℝ))) :
    let x := γ*s.depth z.L z.R z.j
    Peak.Curvature.Raw (100*max V C) x (s.size z^2) (exp (-(4*x))) (s.diff r z.L z.R z.j t) := by
  intro x
  have hf := section_measurable (g := s.diff r z.L z.R z.j) (Scene.diff_measurable hδ hr hz ht) t
  exact raw_of_bands (f := s.diff r z.L z.R z.j t) (x := x) (z := s.size z^2)
    hC hV (mul_nonneg hg.le (Scene.interior hz ht).1) (sq_nonneg (s.size z))
    (exp_pos (-(4*x))).le hf h₁ h₂

theorem join (hδ : δ ≤ 1) (hr : s.Room r δ C₀)
    (hg : 0 < γ) (h₁ : Small s r γ) (h₂ : Large s r γ) : s.RawBound r γ := by
  obtain ⟨U,hu,hu',V,hV,N,η,hη,h₁⟩ := h₁
  obtain ⟨W,hw,hw',C,hC,M,ξ,hξ,h₂⟩ := h₂
  have hc : 1 ≤ max V C := hC.trans (le_max_right ..)
  refine ⟨U ∩ W,hu.inter hw,subset_inter hu' hw',100*max V C,by linarith only [hc],
    max s.threshold (max N M),min η ξ,lt_min hη hξ,?_⟩
  intro z hz hO hn hζ t ht x
  obtain ⟨hT,hh⟩ := max_le_iff.mp hn
  obtain ⟨hN,hM⟩ := max_le_iff.mp hh
  obtain ⟨hη,hξ⟩ := le_min_iff.mp hζ
  exact finish_visit hδ hr hz hT t hC hV hg (h₁ z hz (fun a h => (hO a h).1) hN hη t ht)
      (h₂ z hz (fun a h => (hO a h).2) hM hξ t ht)

theorem uniform (ha : Final.Moment.MixedAt s) (hb : Final.Moment.Short s)
    (hc : Final.Moment.TrimControl s) : s.Uniform s.RawBound := by
  obtain ⟨δ,hδ,C₀,h₀,h⟩ := Scene.uniform_and (small ha hb hc) (large_of_mixed ha)
  refine ⟨δ,hδ,C₀,h₀,?_⟩
  intro r hr
  filter_upwards [self_mem_nhdsWithin,h r hr] with γ hγ hγ'
  exact join hδ.2 hr hγ hγ'.1 hγ'.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
