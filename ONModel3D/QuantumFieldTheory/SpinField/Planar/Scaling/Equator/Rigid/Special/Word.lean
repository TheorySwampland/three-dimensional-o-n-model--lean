module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment.Circuit

/-! Approximate the full separated magnetic word using the genuinely
averaged tensor. The physical velocity and the magnetic weights use
the same real spacing throughout the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed.Construction
open Trace.Source.Local.Report
open Trace (Motion)
open Selection Selection.Observation Selection.Observation.Estimate
open Ward
open Discrete.Common
open Discrete.Cover
open Discrete.Change.Coarse (trajectory)
open Peak.Wall (terminal)
open Response (mesh)
open Speed (spacing error)
open Mesh
open Mesh.Root (Nets)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {α κ A D β P ξ σ d : ℝ} {k m : ℕ}

def reading (ν : Grid.Law) (q : Motion) (a : Spacing) (U : Discrete.Raw)
    (H M r : ℕ) (l : Fin m → Fin 2) (x : Fin m → Site) :=
  Stream.reading ν a U l x M (extension a H M r x (marks q a x))

def weighted (ν : Grid.Law) (q : Motion) (a : Spacing) (U : Discrete.Raw)
    (H M r : ℕ) (i : Separate.Test) :=
  ∑ x ∈ Tail.points ν a i, Estimate.weight ν a i.f x * reading ν q a U H M r i.l x

theorem symmetric (ν : Grid.Law) (hk : 4 ≤ (k:ℝ)) (D α κ A t : ℝ) (ω) :
    (trajectory ν k hk D α κ A t ω).IsSymm :=
  Discrete.Change.smooth_symmetric (Grid.gaussian_symmetric ν hk D _ _) _ ω

theorem word_estimated (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (ht : TensorWindow (trajectory ν k hk D α κ A) ξ)
    (i : Separate.Test) (hn : 0 < i.n)
    (hu : Discrete.Change.Rigid.More.Uniform i.n ν (Grid.Window.standard k hk) k D β P)
    (h : ℝ) (hh : 0 < h) (h₁ : h ≤ 1) (hi : FixedRadius ν i h) :
    ∀ᶠ t in atTop, ∀ q : Motion,
      let a := spacing t
      let U := trajectory ν k hk D α κ A t
      let H := wordRadius a h
      let M := horizon a (error ξ t ^ σ)
      let r := Contact.width ξ (3*σ) t
      |derivative ν q a i - weighted ν q a U H M r i| ≤
        (∏ j, Contact.size (i.f j)) * (2 * error ξ t) := by
  have hd := (zero_lt_one.trans hA).le
  have hf := coarse hν (Grid.Window.standard k hk) hk hc hr hp hA hsize hβ hP hu
    hξ hξ₁ hσ hδ ht hn
  filter_upwards [hf,eventually_sizes hξ hξ₁ hσ hh h₁,Blur.eventually_room hξ hξ₁ hσ,
    Interpolation.eventually_width hp hd hξ hξ₁ hσ hδ,Stokes.scale hp hd,
    eventually_ge_atTop (0:ℝ),Peak.Wall.trajectory_local hν hk D hp hd]
      with t ht hs hl hw he ht₀ hU
  intro q a U H M r
  let b := mesh (terminal t)
  obtain ⟨_,_,hU,_,_⟩ := hU
  have hsym := symmetric ν hk D α κ A t
  have h₀ := Interpolation.reciprocal ht₀
  have hz := (varianceUnit ν (Threshold.twoPoint_nonneg hν) b).property
  have hw₀ := mul_nonneg he.spacing.le (zero_le_one.trans he.depth)
  rw [derivative,weighted,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine Increment.total_le (pow_pos hz i.n) (mul_nonneg zero_le_two (Speed.error_pos ξ t).le)
    (Stream.word_mass hν ht₀ i.f _) ?_
  intro x hx
  have p := hs.points hi x hx
  have e := experiment hs p (Interpolation.word_room hs) hl.1 hl.2 h₀.1 h₀.2.1 h₀.2.2
    hw.1 hw₀ (marks_bound q b hs hi hx)
  have hm := ht e i.l
  rw [work_rescale] at hm
  have hc := ((scaled a b H x (marks q a x)).soft r).reading_eq hν hU hsym i.l x M
  unfold reading extension
  rw [hc]
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
