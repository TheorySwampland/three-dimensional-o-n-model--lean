module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On a sampled visit the physical reading of the force is fixed
by the axial derivative of the normalized scalar label. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter Set Real Stress.Fixed Peak Peak.Curvature Peak.Wall
open Stress.Fixed.Construction.Mesh
open StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Quiet.Profile (Primitive)
open WallFilter (grad layer mem_layer)
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Selection.Threshold (Fiber)
open Thermal.Dose.Transport.Physical (radial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open scoped Topology
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : Fiber} {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E →ₗᵢ[ℝ] H} {U : H}

theorem output_smul (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (s c : ℝ) (x : H) :
    Width.output J l p s (c • x) = c • Width.output J l p s x := by
  rw [← Complex.coe_smul c, Width.output, Width.output, map_smul, map_smul, Complex.coe_smul]

section Axis

variable {ι : Type*} {u : Ultrafilter ι} {N : ι → ℕ} {R : ι → ℝ}
    {C : Frame P (u : Filter ι)} {X : ι → Observable} {n : ℕ}

theorem Label.mem_layer (h : Label C N j J l p X n U) :
    U ∈ layer (radial J l p (exp (-1))) (n : ℝ) :=
  WallFilter.mem_layer.mpr (h.degree.trans (Complex.coe_smul _ _).symm)

theorem Label.axial [CompleteSpace P.E] (h : Label C N j J l p X n U)
    (h₀ : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (hR : Tendsto (fun i => R i / N i) u (𝓝 1)) (hX : PowerPrice u N X n)
    {v : H} {t : ℝ} (ht : 0 < t)
    (hd : HasDerivAt (fun s : ℝ => s ^ (-(n : ℝ)) • Width.output J l p s U) v t) :
    Width.Reading C N j (fun i => grad (R i) (X i) 2) t (-v) := by
  let b := t / 16
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨D, hD, hp⟩ := hX
  refine axis_gradient h₀ hn (radius_limit hn hb) hb (by unfold b; linarith only [ht])
    hR (div_pos hD (pow_pos hb n)) (hp _ hb) j ?_ hd
  intro s hs
  rw [rpow_neg (ht.trans_le hs).le, rpow_natCast, ← output_smul]
  exact h.read s (ht.trans_le hs)

end Axis

variable {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F O : Set Z} {m : Z → ℝ}
    {b : ℝ → ℝ} {t₀ c B : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : Grid.Law} {V : ℕ → Fin 3 → Observable} {A : ℕ → Observable}
    {T : Template b} {u : Ultrafilter ℕ} {C : Frame P (u : Filter ℕ)}

theorem primitive_force [CompleteSpace P.E]
    (hν : IsFreeBoundaryState betaChi ν) (h₀ : Current.BoundedTwist)
    (hz : ∀ n, Sample.Valid E (z n)) (hd : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hc : 0 < c) (hB : 0 < B)
    (hp : ∀ᶠ n in atTop, Primitive ν (V n) (exp (z n).j) (atStep E (z n)) c B
      (z n).ν (Sample.size E (z n)) (A n))
    (hV : ∀ n, V n 2 = T.X (z n).j) (hu : (u : Filter ℕ) ≤ atTop)
    (h : Label C (fun n => terminal (z n).j) j J l p (stepReading E z A) 3 U)
    {v : H} (hD : HasDerivAt (fun s : ℝ => s ^ (-(3 : ℝ)) • Width.output J l p s U)
      (-Width.output J l p 1 v) 1) :
    Width.Reading C (fun n => terminal (z n).j) j
      (Width.normalized T (fun n => (z n).j) (Sample.size E ∘ z)) 1
      (Width.output J l p 1 (-(1 / 3 : ℝ) • v)) := by
  have ht : Tendsto (fun n => ((z n).j : ℝ)) u atTop :=
    (tendsto_atTop_mono (fun n => (hz n).depth_le) hd).mono_left hu
  have he : Tendsto (fun n => exp (z n).j / terminal (z n).j) u (𝓝 1) := by
    simpa only [Function.comp_apply, terminal, inv_div, inv_one] using
      (tendsto_nat_floor_div_atTop.comp (tendsto_exp_atTop.comp ht)).inv₀ one_ne_zero
  have h₁ := h.axial h₀ (tendsto_terminal.comp ht) he
    (primitive_price hz hd hv hc hp hB hu) one_pos (by simpa using hD)
  rw [neg_neg] at h₁
  rw [output_smul]
  exact gradient_substitute hν h₀ hz hd hv hc hp hV hu one_pos j h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
