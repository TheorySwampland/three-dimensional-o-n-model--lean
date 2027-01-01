module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sampled.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Drive.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Symmetry

/-! Both physical apertures can now move independently,
including at the limiting angular endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Sampled

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Peak Peak.Curvature Peak.Wall
open Final (Scene Rates series)
open Selection.Speed (spacing)
open Equator.Quiet.Profile.Primitive (Family)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {u : Ultrafilter ℕ} {z : ℕ → Sample} {E : s.Correction}

variable {r : Rates} {δ C₀ : ℝ}

namespace Choice

variable (v : Visit s E z u) (hr : s.Room r δ C₀) (q : Choice s E z u)

include v hr

theorem separated (hd : δ ≤ 1) :
    ∀ j ∈ domain, ∀ y : ℕ → ℝ × ℝ, Tendsto y u (𝓝[domain] j) →
      ∀ᶠ h in 𝓝[>] (0:ℝ), Lattice.Separated u q.pair (frames s E z r)
        (windows s E z r) (Sample.size E ∘ z) (Prod.fst ∘ y) (Prod.snd ∘ y) j.1 j.2 h := by
  have h₄ : r.b₄ ≤ r.b := hr.outer.2.trans (mul_le_of_le_one_left hr.exponent.1.le hd)
  have h₂ : r.b₂ ≤ r.b := (hr.inner.2.trans (mul_le_of_le_one_left hr.outer.1.le hd)).trans h₄
  obtain ⟨h₁,h₂,h₃⟩ := Cloud.holes v.valid v.depth v.large hr.inner.1 h₂ r.b₄ r.b_f r.C
  have hf : Tendsto (fun i => (windows s E z r i).f) u atTop :=
    Real.tendsto_exp_atTop.comp
      (((tendsto_atStep v.valid v.depth).mono_left v.large).const_mul_atTop hr.field.1)
  intro j hj y hy
  have hl := hy.mono_right nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact Drive.separated (q.route v hr) q.A (fun _ => rfl)
    (scaled (F := frames s E z r) q.G q.primary (fun _ => rfl))
    (v.bounded r) h₃ h₁ (.of_forall fun _ => le_rfl) h₂ hf
    hl.fst_nhds hl.snd_nhds hj.2 hh

theorem measured (T : ℝ) (hT : 0 < T) (ρ : ℝ) (hρ : 0 < ρ) (n a : ℝ) :
    Measurable (fun y => Cap.profile (Motion.unitField q.pair q.d) q.d T y (Cap.localized n ρ y) a) :=
  Surface.profile (q.route v hr) q.A (fun _ => rfl) q.range.1 hT hρ n a

omit v hr in
theorem symmetry : ∀ L x y, q.pair L x y = q.pair L y x :=
  Optics.symmetry q.A q.G.tends q.φ q.d

end Choice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Sampled
end
