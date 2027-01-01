module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The actual phase-averaged derivative is controlled by
the two compensated scalar kernels with an exponential error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r₀ v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
variable {B G : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {γ C₀ L M T : ℝ}
open Peak (Sample)
open Peak.Exchange (band band_mono)

variable {d e q θ C₁ : ℝ}

def General (o : Scene hν hS hp) :=
  o.Uniform fun r γ => ∃ C ≥ (1:ℝ), o.Late (Error o r γ C)

theorem late (hb : Optics.Constants ν B) (a : Order r d L) (b : Small r L T J γ δ)
    (hd : δ ∈ Ioc (0:ℝ) (1/2)) (hδ : 2*δ ≤ ε)
    (h₁ : o.Late (Reading o r (4*r.b_x) L)) (h₂ : o.Late (Reading o r γ L))
    (h₃ : o.Late (Outside o r γ T ε)) (h₄ : o.Late (Final.Contact.Bound o r γ J)) :
    ∃ C ≥ (1:ℝ), o.Late (Error o r γ C) := by
  obtain ⟨τ,ht,hu⟩ := power a.positive a.hole
  have hm : ∀ᶠ M : ℝ in atTop, 80 ≤ r.b_x*M ∧ 2 ≤ r.b_h*M :=
    ((tendsto_id.const_mul_atTop a.positive).eventually_ge_atTop _).and
      ((tendsto_id.const_mul_atTop a.sensor).eventually_ge_atTop _)
  refine ⟨_,constant_ge hb.price.1 τ δ,?_⟩
  refine ((Scene.Late.depth o o.threshold).and
    ((Rate.late o hm).and (h₁.and (h₂.and (h₃.and h₄))))).mono ?_
  rintro z hz ⟨hn,⟨hx,hq⟩,h₁,h₂,h₃,h₄⟩
  exact sample hb a b ht hd hδ hu hz hn rfl hx hq h₁ h₂ h₃ h₄

theorem general (hh : Uniform o) (hd : Distant o)
    (hc : Final.Contact.General o) : General o := by
  obtain ⟨B,hb⟩ := Optics.constants hν
  obtain ⟨L,hL,d,hd₀,C,hC,h₁⟩ := hh
  obtain ⟨d₁,hd₁,C₁,_,h₂⟩ := hd
  obtain ⟨J,_,d₂,hd₂,C₂,_,h₃⟩ := hc
  obtain ⟨e,he,hed,he'⟩ := order (o := o) hd₀ hL
  refine ⟨min e (min d₁ d₂),⟨lt_min he.1 (lt_min hd₁.1 hd₂.1),(min_le_left ..).trans he.2⟩,
    max C (max C₁ C₂),hC.trans (le_max_left ..),fun r hr => ?_⟩
  have h := Scene.relax hr (min_le_left ..) (le_max_left ..)
  have ha := he' r C h
  have hn := h₁ r (Scene.relax h hed le_rfl)
  have hl := hn (4*r.b_x) ⟨mul_pos (by norm_num) ha.positive,ha.allowed⟩
  have hf := h₂ r (Scene.relax hr ((min_le_right ..).trans (min_le_left ..))
    ((le_max_left ..).trans (le_max_right ..)))
  have hg := h₃ r (Scene.relax hr ((min_le_right ..).trans (min_le_right ..))
    ((le_max_right ..).trans (le_max_right ..)))
  obtain ⟨T,_,ε,hε,hf⟩ := hf
  let δ := min (1/2) (ε/2)
  have hδ : δ ∈ Ioc (0:ℝ) (1/2) := ⟨lt_min (by norm_num) (half_pos hε),min_le_left ..⟩
  filter_upwards [hf,hg,ha.eventual hδ.1 T J,
    Ioc_mem_nhdsGT (mul_pos hd₀.1 hr.field.1)] with γ hf' hg' he₀ hγ
  exact late hb ha he₀ hδ (by unfold δ; linarith only [min_le_right ((1:ℝ)/2) (ε/2)])
    hl (hn γ hγ) hf' hg'

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
