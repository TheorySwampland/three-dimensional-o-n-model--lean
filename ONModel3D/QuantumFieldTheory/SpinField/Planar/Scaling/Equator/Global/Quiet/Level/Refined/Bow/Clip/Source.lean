module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One choice of exponents and a scale threshold for all
orientations and all admissible clipping windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Filter Real Set
open Bow.Fan (width ArcPrice)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

def Available (F : Readout) (t : ℝ × ℝ → ℝ) (C : ℝ) :=
  ∀ ν > (0:ℝ), ∃ μ ∈ Ioo (0:ℝ) ν, ∃ m : ℕ, 0 < 1/(m:ℝ) ∧
    1/(m:ℝ) < μ ∧ 1/(m:ℝ) < 1/10 ∧
    ∃ D > (0:ℝ), ∃ σ > (0:ℝ), ∃ ε > (0:ℝ), ∀ β ∈ Ioc (0:ℝ) ε,
      ∀ l : ℝ, Fan.width m β ^ (1-μ) ≤ l →
        Fund F t C β (Fan.width m β) l (D*β^(1+σ))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {t : ℝ × ℝ → ℝ} {C : ℝ}

theorem available (N : Edge.Network G) (hw : Edge.Wings G) (hs : Slice.Separated G x t)
    (hc : Terminal.Estimate (Slice.entropy G x t) t) (ha : ArcPrice G x t)
    (hC : 1 ≤ C) : Available (Slice.entropy G x t) t C := by
  intro ν hν
  obtain ⟨μ,hμ,D,hD,a,hp,ε,hε,hcut⟩ := hc 16 C hC ν hν
  have ho : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨m,hmain,hm,h₁,h₂,h₃⟩ := ((ha 50000 (by norm_num)).and
    ((eventually_gt_atTop (0:ℕ)).and ((ho.eventually_lt_const hμ.1).and
      ((ho.eventually_lt_const (by norm_num : (0:ℝ) < 1/10)).and
        (ho.eventually_lt_const (by positivity : 0 < a/(2*(1+a)))))))).exists
  obtain ⟨E,hE,b,hb,δ,hδ,hupper⟩ := hmain
  have hv : ∀ᶠ w in 𝓝[>] (0:ℝ), Edge.Paid G 50000 w :=
    hw 50000 1 (by norm_num) one_pos
  obtain ⟨r,hr,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hv
  let σ := min (1/8:ℝ) (min (a/2) b)
  have hσ : 0 < σ := lt_min (by norm_num) (lt_min (half_pos hp) hb)
  have hη := lt_min one_pos (lt_min hδ (lt_min (pow_pos hε 2) (pow_pos (half_pos hr) 2)))
  refine ⟨μ,hμ,m,by positivity,h₁,h₂,1+E+16*D,by positivity,σ,hσ,_,hη,?_⟩
  intro β hβ l hl
  obtain ⟨hi,hj⟩ := le_min_iff.mp hβ.2
  obtain ⟨hk,hm'⟩ := le_min_iff.mp hj
  obtain ⟨hn,hq⟩ := le_min_iff.mp hm'
  have hβ' : β ∈ Ioc 0 1 := ⟨hβ.1,hi⟩
  have hη' : 1/(m:ℝ) ≤ 1/2 := by linarith only [h₂]
  have hh := width_small hη' hβ' hε hn
  have hhh := width_small hη' hβ' (half_pos hr) hq
  have hpaid := he (show Fan.width m β ∈ Ioo 0 r from
    ⟨hh.1,hhh.2.trans_lt (half_lt_self hr)⟩)
  have hc' : Payment C (Fan.width m β) l (D * Fan.width m β ^ (1+a)) (Slice.entropy G x t) t :=
    hcut _ hh _ hl
  have hu : Ceiling G x t C β (Fan.width m β) l (E*β^(1+b)) := by
    intro g X Y h hn' hg θ ht
    exact hupper β ⟨hβ.1,hk⟩ θ ht (sectionAt X θ) (sectionAt Y θ) (g θ) (h θ ht).sweep
      (hg θ ht).1 (hg θ ht).2 (h.ready hn' ht)
  have h₀ := hβ.1
  exact (pay N hpaid hs hc' hu (by positivity)).mono (combine hβ' hD hE hp h₃ h₂ le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
