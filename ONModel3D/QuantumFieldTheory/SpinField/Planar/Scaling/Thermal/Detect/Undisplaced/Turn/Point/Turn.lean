module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Seam.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Seam.Curves

/-! Local charts of a turned word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Angular

variable {β : ℝ}

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Grid (Law)
open Shear (projection Gap Regular gamma)
open Real (exp)
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

variable {ν : Grid.Law} {R A B N γ η b : ℝ} {t j k : Fin 3} {n : ℕ}

open Grid (turn)
open Harmonic (coord)

variable {θ s : ℝ} {x : Config 2 n}

namespace Frame
open Stress.Fixed.Construction.Mesh.Rotation.Angular.Frame

variable (F : Frame ν R A t j)

theorem graph_bound (hν : Row β ν) (hA : 0 < A)
    (h : t ≠ j) (l : Fin n → Fin 2) (x : Config 2 n) (e : Equiv.Perm (Fin n))
    (s b : ℝ) (hr : Cone.Range 3 R γ η (b*Complex.I))
    (ho : ∀ i k : Fin n, i < k → γ*η ≤ Shear.rotate h s x (e k) t - Shear.rotate h s x (e i) t)
    {w : ℝ} (hw : 0 ≤ w) :
    ‖F.graph l x e w (Harmonic.coord s b)‖ ≤ w * Cone.leg A γ η b ^ n := by
  rw [graph, Harmonic.coord, F.sample_turn h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  apply mul_le_mul_of_nonneg_left _ hw
  have hh : 0 ≤ γ*η := (mul_pos hr.hγ hr.hη).le
  have hu := (Frame.sample_norm F) hν hA hr l (embed ∘ Shear.rotate h s x) e (by
    intro i k hi
    apply vertical_gap
    · simpa [embed] using hh.trans (ho i k hi)
    · simp [embed]
    · simp [embed]
    simp only [Function.comp_apply, embed, Complex.sub_re, Complex.ofReal_re]
    linarith only [ho i k hi, hh])
  simpa using hu

end Frame

open Seam (targets samples)
open NonGaussian (betaChi)

variable {d : ℕ}

theorem chart (P : Frames ν R A) (hν : Row β ν)
    (hA : 0 < A) (ha : A ≤ N) (hN : 2000 ≤ N) (hR : exp (N^200) ≤ R)
    (hready : Seam.SampleReady 1000 N R) (hd : (d:ℝ) ≤ N)
    (h : t ≠ j) (l : Fin (2*d) → Fin 2) (x : Config 2 (2*d))
    (hη : cutoff R ≤ η) (hu : η ≤ 1) (hx : Shear.Gap t j η x)
    (hθ : Shear.Regular t j (Shear.gamma N/2) (Shear.rotate h θ x)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ s : ℝ, |s-θ| ≤ 2*(N^121)⁻¹ →
        Seam.Fits N R (Seam.targets h x s) (Seam.samples ν R (Angular.weight d η) l) (F s) ∧
        ‖F s - ((Angular.weight d η * pointMoment ν R l (Shear.rotate h s x):ℝ):ℂ)‖ ≤ exp (-(2*N^9)) ∧
        ∀ b : ℝ, |b| ≤ 4*N^16 → ‖F (Harmonic.coord s b)‖ ≤ exp (1000*N^17) ∧
          F (Harmonic.coord s b) = weighted (signal P) d t j l (Shear.rotate h s x) b η := by
  let e := axisOrder t (Shear.rotate h θ x)
  let w := Angular.weight d η
  let Q := P t j h
  have hp := (cutoff_pos ((Real.exp_pos _).trans_le hR)).trans_le hη
  have hn : ((2*d:ℕ):ℝ) ≤ 2*N := by push_cast; linarith only [hd]
  have hw : 0 ≤ w := by unfold w Angular.weight; positivity
  have hw' : w ≤ 1 := pow_le_one₀ hp.le hu
  have hm : ∀ b : ℝ, |b| ≤ 4*N^16 →
      w * Cone.leg A (Shear.gamma N/2) (η/2) b ^ (2*d) ≤ exp (1000*N^17) := by
    intro b hb
    unfold w
    rw [weight_eq]
    exact leg_disk hN hA ha hp hu hb hn
  obtain ⟨he,hr⟩ := Seam.coordinate_range hN hR hη hu
  have hz : |(0:ℝ)| ≤ 4*N^16 := by rw [abs_zero]; positivity
  refine ⟨Q.graph l x e w, Q.graph_holo _ _ _ _, ?_⟩
  intro s hs
  have ho := local_order h hN hx hθ hs
  have ht := (Frame.sampled Q) hν hA (hr 0 (by simpa using hz)) he
    l (Shear.rotate h s x) e ho hw hw' hn hN hR (hm 0 hz)
  have hr' := Seam.Sampled.trace (h := h) (x := x) (s := s) ht hready
    (Q.graph_real h l x e w s)
  refine ⟨hr'.1, hr'.2, ?_⟩
  intro b hb
  have hbb := hr (b*Complex.I) (by simpa using hb)
  refine ⟨((Frame.graph_bound Q) hν hA h l x e s b hbb ho hw).trans (hm b hb), ?_⟩
  exact graph_signal P h l x e η s b fun i k hi =>
    sub_pos.mp ((mul_pos hbb.hγ hbb.hη).trans_le (ho i k hi))

theorem localCharts (A : ℝ) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, exp (N^200) ≤ R →
      ∀ (β : ℝ) (ν : Grid.Law), Row β ν → ∀ P : Frames ν R A,
      LocalCharts ν (signal P) R N 1000 := by
  filter_upwards [eventually_ge_atTop (2000:ℝ), eventually_ge_atTop A,
    Seam.sample_ready 1000] with N hN ha hready
  intro R hR β ν hν P d _ hd t j h l x η hη hu hx θ σ hθ
  cases σ
  · exact chart P hν hA ha hN hR (hready R hR) hd h l x hη hu hx hθ
  have hx' : Shear.Gap j t η x := by
    intro i k hik
    rw [Shear.projection_swap]
    exact hx i k hik
  rw [Shear.rotate_swap] at hθ
  obtain ⟨F,hf,hf'⟩ := chart P hν hA ha hN hR (hready R hR) hd h.symm l x hη hu hx' hθ
  refine ⟨fun z => F (-z), hf.comp differentiable_id.neg, ?_⟩
  intro s hs
  obtain ⟨h₁,h₂,h₃⟩ := hf' (-s) (by rwa [neg_sub_neg,abs_sub_comm])
  have ht : Seam.targets h.symm x (-s) = Seam.targets h x s := by
    funext i
    exact congrArg (fun y : Config 2 (2*d) => y i.1 i.2) (Shear.rotate_swap h s x).symm
  rw [ht, Complex.ofReal_neg] at h₁
  rw [← Shear.rotate_swap h, Complex.ofReal_neg] at h₂
  refine ⟨h₁,h₂,?_⟩
  intro b hb
  have hc : Harmonic.coord (-s) (-b) = -Harmonic.coord s b := by unfold Harmonic.coord; push_cast; ring
  have he := h₃ (-b) (by rwa [abs_neg])
  rw [hc, ← Shear.rotate_swap h] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular
end
