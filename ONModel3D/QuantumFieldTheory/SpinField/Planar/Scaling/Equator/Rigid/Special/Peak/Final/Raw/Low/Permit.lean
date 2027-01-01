module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Supply
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The motion window is open throughout the requested range
once the angular exponent has been chosen and the visit is deep. -/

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

def Uncovered (s : Scene hν hS hp) (r : Rates) (z : Sample) (γ : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ σ ∈ Icc (exp (-(γ*s.depth z.L z.R z.j))) 1,
    Unmasked (visit s r z t σ (exp (-(s.depth z.L z.R z.j))))

theorem permits (hδ : δ ≤ 1/2000) (hc : 1 ≤ C₀) (hr : s.Room r δ C₀) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), 0 < γ ∧ γ ≤ r.b_x/8 ∧ s.Deep (fun z => Uncovered s r z γ) := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (div_pos hr.annulus.1 (by norm_num : (0:ℝ)<8))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with γ hγ hg
  change 0 < γ at hγ
  have hl : δ ≤ 1 := hδ.trans (by norm_num)
  have hb := hr.exponent.2.trans hδ
  have ha := hr.outer.2.trans (mul_le_of_le_one_left hr.exponent.1.le hl)
  have hi := hr.inner.2.trans (mul_le_of_le_one_left hr.outer.1.le hl)
  have hf := hr.field.2.trans (mul_le_of_le_one_left hr.inner.1.le hl)
  have ht := hr.sensor.2.trans (mul_le_of_le_one_left hr.field.1.le hl)
  have hx := hr.annulus.2.trans (mul_le_of_le_one_left hr.sensor.1.le hl)
  have he : 2*r.b₂+2*r.b_x+γ < 1 := by linarith only [hg,hb,ha,hi,hf,ht,hx]
  obtain ⟨M,hm⟩ := eventually_atTop.1
    (gate_eventually (zero_lt_one.trans_le (hc.trans hr.factor)) hr.inner.1 hγ he)
  obtain ⟨η,hη,N,hn⟩ := depth_large s one_pos (max M 0)
  refine ⟨hγ,hg.le,η,hη,N,?_⟩
  intro z hz hd hξ t ht σ hσ
  have hi := max_le_iff.mp (hn z hz hd hξ)
  exact hm (s.depth z.L z.R z.j) (by linarith only [hi.1,hi.2]) (s.frame r z.L z.R z.j)
    r.b r.b₄ r.b_f r.b_h t σ ht.2 hσ.1

theorem access (hδ : δ ≤ 1/2000) (hr : s.Room r δ C₀)
    (hg : γ ≤ r.b_x/8) (hU : Uncovered s r z γ)
    (hn : 1000 ≤ angularDepth s r z) (h : Active s r z m C K ε)
    {t σ : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hs : σ ∈ Icc (exp (-(γ*s.depth z.L z.R z.j))) 1) :
    Access (visit s r z t σ (exp (-(s.depth z.L z.R z.j)))) C K ε (s.size z)
      (r.b_f*s.depth z.L z.R z.j/100) m := by
  have hp : 0 ≤ angularDepth s r z := (by norm_num : (0:ℝ) ≤ 1000).trans hn
  have hm : 0 ≤ s.depth z.L z.R z.j := nonneg_of_mul_nonneg_right hp hr.annulus.1
  have hb : γ*s.depth z.L z.R z.j ≤ angularDepth s r z/8 := by
    unfold angularDepth
    linarith only [mul_le_mul_of_nonneg_right hg hm]
  have hh := (exp_le_exp.mpr (neg_le_neg hb)).trans hs.1
  have hc : σ ∈ Icc (exp (-(angularDepth s r z))) (exp (angularDepth s r z)) :=
    ⟨(exp_le_exp.mpr (by linarith only [hp])).trans hh,hs.2.trans (one_le_exp hp)⟩
  obtain ⟨hv,hr'⟩ := h _ ht _ hc _ (exp_pos (-(s.depth z.L z.R z.j)))
  exact ⟨hv,hr',windowed hδ hr hn _ _ hc,hU t ht σ hs,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
