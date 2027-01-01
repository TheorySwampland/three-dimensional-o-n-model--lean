module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rim.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Assembly.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the actual point panels and scalar Ward
variation with a single choice of rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Rim

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource Pricing)
open Source.Representation
open Source.Lattice (siteAt)
variable {B C D K : ℝ}

open Equator.Quiet.Profile.Insertion (kernel kernel_zero)
variable {E h M D₀ E₀ : ℝ} {c : Point 2}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {δ d δ₀ γ C₀ V L J : ℝ}
open Peak (Sample)
open Optics (Moderate)

def General (o : Scene hν hS hp) :=
  o.Uniform fun r γ => ∃ C ≥ (1:ℝ), o.Late (Reading o r γ C)

theorem uniform (hv : Variation.Fixed o) : General o := by
  obtain ⟨B,hb⟩ := Optics.constants hν
  obtain ⟨K,hk,hc⟩ := Boundary.controlled
  have hp := hb.price.1
  obtain ⟨J,hj,h₁⟩ := visit (Single.panels o (show 1 ≤ B^2 from one_le_pow₀ hp) (le_refl (1:ℝ)))
  obtain ⟨δ,hδ,δ₀,hd,C₀,h₀,h₂⟩ := hv (B^2) (zero_lt_one.trans_le (one_le_pow₀ hp))
  obtain ⟨L,hL,hb₁,hb₂,hb₃,hb₄⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((Band.eventual_price Rate.bulk_growth).and
    ((Band.eventual_price (Rate.edge_growth hp le_rfl le_rfl)).and
    ((Band.eventual_price (Rate.optical_growth hp)).and
      (Band.eventual_price (growth hp hj)))))).exists
  have hg : Rate.Growth B 1 1 L := ⟨hb₁,hb₂,hb₃⟩
  obtain ⟨d,he,ha⟩ := Rate.safety hd (show (1:ℝ)/8 ∈ Ioc (0:ℝ) 1 by
    constructor <;> norm_num) L 1 1 1
  refine ⟨d,he,C₀,h₀,fun r hr => ?_⟩
  obtain ⟨V,hv,hV⟩ := h₂ r (Scene.relax hr ha.ward le_rfl)
  have hw : o.Late (Rate.WardAt o r B V δ) := hV
  have hs := h₁ r (Scene.relax hr ha.single h₀)
  have hm : ∀ᶠ M : ℝ in atTop, 2 ≤ r.b_x*M ∧ K ≤ exp (r.b_x*M) ∧
      8000000 ≤ exp (r.b_f*M) := by
    have tx := tendsto_id.const_mul_atTop hr.annulus.1
    have tf := tendsto_id.const_mul_atTop hr.field.1
    exact (tx.eventually_ge_atTop 2).and (((tendsto_exp_atTop.comp tx).eventually_ge_atTop K).and
      ((tendsto_exp_atTop.comp tf).eventually_ge_atTop _))
  have hγ : ∀ᶠ γ in 𝓝[>] (0:ℝ), γ < r.b_x :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.annulus.1)
  filter_upwards [hγ] with γ hy
  refine ⟨V+1,by linarith only [hv],?_⟩
  refine ((Scene.Late.depth o o.threshold).and (hw.and (hs.and (Rate.late o hm)))).mono ?_
  rintro z hz ⟨hn,hw',hs',hd',hk',hf'⟩
  have ht := ha.order hr hδ le_rfl hL le_rfl le_rfl hy.le (Scene.interior hz hn).1 hd'
  rw [one_mul] at ht
  exact reading hb hk hc hj hg hb₄ hr hv hz hn hw' hs' rfl ht hk' hf'

end Rim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
