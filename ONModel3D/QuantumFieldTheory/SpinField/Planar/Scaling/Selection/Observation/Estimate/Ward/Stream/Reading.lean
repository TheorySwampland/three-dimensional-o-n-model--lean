module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Scale

/-! # The measured strain uses only active cells of the physical mesh -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (blur blur_sub)
open Discrete.Cover (Layout Plateau box_le wordRadius pairRadius Sizes)
open Construction.Displacement (origin_mem)
open Ward.Blur (triple triple_eq triple_sum triple_curl)

variable {n m M r H R : ℕ} {x : Fin n → Site} {a : Spacing} {h : ℝ}
    {y z : Site}
open QFTInfra.Foundation
open Detector (point)
open Discrete (diff)
open Discrete.Common
open Construction.Response
open scoped Topology

variable {F : Difference.Tensor}

open Discrete (moment moment_sum moment_smul tensor Window Raw)
open Construction.Displacement (step_mem negative_mem)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Raw}
    {l : Fin n → Fin 2} {B : ℝ} {W : Window n}

open Source.Local.Report.External (Region)

variable {N l₀ : ℕ} {w : ℝ} {A : Stokes.Potential}

theorem strain_zero {o c : Point 2} (hw : 0 ≤ w)
    (hf : Flux.Flat (Flux.field (Stokes.velocity A)) o w c) :
    Stress.strain (Stokes.velocity A) o = 0 := by
  have h := hf o (by simpa only [sub_self,norm_zero] using hw)
  have hv (i : Fin 3) : fderiv ℝ (Stokes.velocity A i) o = 0 := by
    have he : ⇑(Stokes.velocity A i) =ᶠ[𝓝 o] fun _ => c i :=
      h.mono (fun _ ht => congrFun ht i)
    rw [he.fderiv_eq,fderiv_const_apply]
  ext i j
  simp only [Stress.strain,Matrix.of_apply,hv,zero_apply,add_zero,zero_div,Matrix.zero_apply]

theorem reading_active (hw : 0 ≤ w)
    (ht : Region A (point (mesh N) ∘ x) (point (mesh N) ∘ x) N w (active M m x))
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Raw) (l : Fin n → Fin 2)
    (z : Fin n → Site) :
    reading ν (mesh N) U l z M A =
      ∑ y ∈ active M m x, moment ν l z (fun ω =>
        contraction (Stress.strain (Stokes.velocity A) (point (mesh N) y)) (U ω)) y := by
  symm
  refine Finset.sum_subset (active_subset M m x) ?_
  intro y _ hy
  obtain ⟨c,hc⟩ := ht.flat y hy
  have he : Stress.strain (Stokes.velocity A) (point (mesh N) y) = 0 :=
    strain_zero (by positivity : 0 ≤ 2*w) hc
  rw [he]
  simp [moment,contraction,QFTInfra.LatticeMaximalCorrelation.shift]

def main (a b : Spacing) (h : ℝ) (M r : ℕ) (x : Fin n → Site) :=
  extend b M (soft r (word b (wordRadius a h) x))

def reference (a b : Spacing) (h : ℝ) (M r : ℕ) (x : Fin 2 → Site) :=
  extend b M (soft r (pairPotential b (wordRadius a h) (pairRadius a h x) x))

theorem word_reading (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U l₀ B) (hs : ∀ ω, (U ω).IsSymm)
    (p : Layout m (wordRadius a h) M x) (hh : 32*m ≤ wordRadius a h)
    (hm : 8 ≤ m) (hr : 3*r ≤ m) (hn : 0 < n) (l : Fin n → Fin 2) (b : Spacing) :
    Tail.gradient ν a U l (Blur.wordWindow a m M p.pos hn h r) x =
    reading ν b U l x M (main a b h M r x) := by
  refine (gradient hν hU hs l p.pos (Blur.word_rigid p hm (by omega) hn hr)
    (Blur.word_far p hr) (word_curl a h r x).symm).trans ?_
  exact ((word_scaled a b (wordRadius a h) x).soft r).reading_eq hν hU hs l x M

theorem pair_reading (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U l₀ B) (hs : ∀ ω, (U ω).IsSymm)
    {x : Fin 2 → Site} (p : Layout m (pairRadius a h x) M x)
    (ho : 8 * wordRadius a h ≤ M) (hh : 32*m ≤ pairRadius a h x)
    (hm : 8 ≤ m) (hr : 3*r ≤ m) (l : Fin 2 → Fin 2) (b : Spacing) :
    Tail.gradient ν a U l (Blur.pairWindow a m M p.pos h r) x =
    reading ν b U l x M (reference a b h M r x) := by
  refine (gradient hν hU hs l p.pos (Blur.pair_rigid p hm (by omega) ho hr)
    (Blur.pair_far p ho hr) (Blur.pairField_eq a h r x)).trans ?_
  exact ((pair_scaled a b (wordRadius a h) (pairRadius a h x) x).soft r).reading_eq
    hν hU hs l x M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream
end
