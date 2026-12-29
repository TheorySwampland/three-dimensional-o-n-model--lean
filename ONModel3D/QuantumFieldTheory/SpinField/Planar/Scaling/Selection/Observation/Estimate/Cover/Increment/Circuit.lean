module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Mass

/-! Apply the physical test to both the separated word and its
truncated two-point reference. Their normalized absolute masses pay
the complete sums of the signed work errors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment

open Critical NonGaussian Filter Stress.Fixed.Construction
open Equator.Peak.Wall (terminal)
open Speed (spacing error)
open Response (mesh)
open Mesh (Parameters)
open Ward.Stream (Experiment reading)
open Contact (width)
open Tail (points nodes pairWeight scale)

variable {ν : Mesh.Grid.Law} {α κ A ξ σ : ℝ} {k : ℕ}

open Ward
open Contact (size)

theorem circuit (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (p : RealTest) (i : Separate.Test) (hn : 0 < i.n)
    (h : ℝ) (hh : 0 < h) (hu : h ≤ 1) (hi : FixedRadius ν i h)
    (hpoint : ∀ m, 0 < m → pointwise hν W H k α κ A ξ σ m) :
    Ward.Blur.CircuitBound ν (fun t => Mesh.sample
      (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) A (terminal t)) p i h ξ σ := by
  let D := max (∏ j, size (i.f j)) (∏ _ : Fin 2, size p)
  have hD : 0 ≤ D := le_trans (Finset.prod_nonneg (fun j _ => Contact.size_nonneg (i.f j)))
    (le_max_left ..)
  refine ⟨D,1,hD,zero_lt_one,?_⟩
  filter_upwards [hi.layout p hξ hξ₁ hσ hh hu, Interpolation.eventually_room ν p hξ hξ₁ hσ hh hu,
    Blur.eventually_room hξ hξ₁ hσ, Interpolation.eventually_width hp hA hξ hξ₁ hσ hδ,
    Contact.width_bounds hξ hξ₁ hσ, Common.Stokes.scale hp hA, eventually_ge_atTop (0:ℝ),
    hpoint _ hn,hpoint 2 (by decide)] with t hl hr hs hw hq ht ht₀ hf hg
  let a := spacing t
  let b := mesh (terminal t)
  let s := Tail.scale ξ σ t
  let U := Mesh.sample (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) A (terminal t)
  have hU := Change.sample_local (g := reportScale α κ) (n := terminal t) (A := A)
    hν W H hk ht.length ht.depth (C := 102) le_rfl
  have hsym (ω) : (U ω).IsSymm := Mesh.Grid.tensor_symmetric _ _
  have h₀ := Interpolation.reciprocal ht₀
  have hz := (varianceUnit ν (Threshold.twoPoint_nonneg hν) b).property
  have he : 0 ≤ error ξ t ^ (1:ℝ) := Real.rpow_nonneg (Speed.error_pos ξ t).le _
  have ha : 0 < 2 * a.val := mul_pos two_pos a.property
  have hw₀ := mul_nonneg ht.spacing.le (zero_le_one.trans ht.depth)
  have hm := hl.1.cells
  obtain ⟨S,hS,hT⟩ := Ward.common_support ν a s i p
  refine ⟨S,_,_,hU,hS,hT,?_⟩
  intro P hP
  simp only [Blur.probes,Set.mem_insert_iff,Set.mem_singleton_iff] at hP
  rcases hP with rfl | rfl
  · rw [← Blur.main_work hν hU hS hn hl.1.pos hm (Blur.word_room hl.1) hs.1 hl.2.1,
      abs_mul,abs_of_pos ha,mul_le_mul_iff_right₀ ha]
    refine total_le (pow_pos hz i.n) he ((Stream.word_mass hν ht₀ i.f _).trans
      (le_max_left ..)) ?_
    intro x hx
    have he₁ := hl.2.1 x hx
    rw [Stream.word_reading hν hU hsym he₁ hr.1 hm hs.1 hn i.l b]
    exact hf (Stream.main_experiment hl.1 he₁ hs.1 hs.2 h₀.1 h₀.2.1 h₀.2.2 hw.1 hw₀) i.l
  have hR : ∀ x ∈ nodes ν a s p (width ξ σ t), 4 * width ξ (2*σ) t + 4 ≤ pairRadius a h x := by
    intro x hx
    have := hr.2 x hx
    unfold a
    omega
  rw [← Blur.reference_work hν hU hT hq.1 hl.1.pos hm hl.1.outer hs.1 hl.2.2 hR,
    abs_mul,abs_of_pos ha,mul_le_mul_iff_right₀ ha]
  refine total_le (pow_pos hz 2) he ((Stream.pair_mass hν ht₀ s p _ _).trans
    (le_max_right ..)) ?_
  intro x hx
  have he₂ := hl.2.2 x hx
  have hwide := hr.2 x hx
  rw [Stream.pair_reading hν hU hsym he₂ hl.1.outer hwide hm hs.1 _ b]
  exact hg (Stream.reference_experiment hl.1 he₂ hwide hs.1 hs.2 h₀.1 h₀.2.1 h₀.2.2
    hw.1 hw₀) (fun _ => 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment
