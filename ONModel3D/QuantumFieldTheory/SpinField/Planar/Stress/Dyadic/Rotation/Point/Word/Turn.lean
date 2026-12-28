module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Local

/-!
# Time ordering on a neighborhood of an angle

Real rotations inside a chart leave the order of the letters unchanged.
The addition identities for sine and cosine move the real angle from
the transfer to the point coordinates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open Filter Set
open scoped Topology

open QFTInfra.Foundation
open Grid (Law)
open Shear (projection Gap Regular gamma)
open Real (exp)
open scoped InnerProductSpace ComplexConjugate CStarAlgebra

variable {ν : Law} {R A B N γ η b : ℝ} {t j k : Fin 3} {n : ℕ}

open Grid (turn)
open Harmonic (coord)

variable {θ s : ℝ} {x : Config 2 n}

/-- Keep the permutation selected at the chart center, including when
interpolating the coordinates at another point of the real interval. -/
theorem local_order (h : t ≠ j) (hN : 2000 ≤ N)
    (hx : Gap t j η x) (hθ : Regular t j (gamma N / 2) (Shear.rotate h θ x))
    (hs : |s-θ| ≤ 2*(N^121)⁻¹) :
    let e := axisOrder t (Shear.rotate h θ x)
    ∀ i k : Fin n, i < k →
      (gamma N / 2)*(η / 2) ≤ Shear.rotate h s x (e k) t - Shear.rotate h s x (e i) t := by
  intro e i k hi
  have h₀ : Shear.rotate h θ x (e i) t ≤ Shear.rotate h θ x (e k) t :=
    monotone_axisOrder _ _ hi.le
  have h₁ := hθ (e k) (e i)
  rw [abs_of_nonneg (sub_nonneg.mpr h₀), Shear.rotate, Function.comp_apply, Function.comp_apply,
    ← Grid.turn_sub, Shear.projection_turn, ← Pi.sub_apply, ← Grid.turn_sub] at h₁
  let u := x (e k) - x (e i)
  have h₂ := (le_abs_self _).trans (Shear.turn_variation h u θ s)
  have h₃ := mul_le_mul_of_nonneg_right (hs.trans (Shear.local_margin hN))
    (Shear.projection_nonneg t j u)
  have h₄ := mul_le_mul_of_nonneg_left (hx (e k) (e i) (e.injective.ne hi.ne.symm))
    (margin_pos hN).le
  rw [Shear.rotate, Function.comp_apply, Function.comp_apply, ← Pi.sub_apply, ← Grid.turn_sub]
  dsimp only [u] at h₂ h₃
  linarith only [h₁,h₂,h₃,h₄]

namespace Frame

variable (F : Frame ν R A t j)

theorem link_turn (h : t ≠ j) (s : ℝ) (z : ℂ) (u v : Point 2) :
    F.link (s+z) (embed u) (embed v) =
      F.link z (embed (turn (plane h s) u)) (embed (turn (plane h s) v)) := by
  rw [link, link, Cone.Modes.transfer, Cone.Modes.transfer]
  apply congrArg F.π
  apply ContinuousMap.ext
  intro r
  simp only [Cone.Modes.symbol, ContinuousMap.coe_mk, Cone.multiplier, Cone.time, Cone.space,
    embed, turn_plane_first, turn_plane_second, Shear.turn_other h _ _ F.first.symm F.second.symm,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sin,
    Complex.ofReal_cos, Complex.cos_add, Complex.sin_add]
  congr 1
  ring

theorem sample_turn (h : t ≠ j) (l : Fin n → Fin 2) (x : Config 2 n) (p : List (Fin n))
    (s : ℝ) (z : ℂ) :
    F.sample l (embed ∘ x) (s + z) p = F.sample l (embed ∘ Shear.rotate h s x) z p := by
  unfold sample operator
  simp only [Function.comp_apply, F.link_turn h, Shear.rotate]

def graph (l : Fin n → Fin 2) (x : Config 2 n) (e : Equiv.Perm (Fin n)) (w : ℝ)
    (z : ℂ) :=
  (w:ℂ) * F.sample l (embed ∘ x) z (List.ofFn e)

theorem graph_holo (l : Fin n → Fin 2) (x : Config 2 n) (e : Equiv.Perm (Fin n)) (w : ℝ) :
    Differentiable ℂ (F.graph l x e w) :=
  (F.analytic l (x := fun _ : ℂ => embed ∘ x) (z := id)
    (fun _ _ => differentiable_const _) differentiable_id (List.ofFn e)).const_mul _

theorem graph_real (h : t ≠ j) (l : Fin n → Fin 2) (x : Config 2 n)
    (e : Equiv.Perm (Fin n)) (w s : ℝ) :
    F.table l e w (fun i => (Seam.targets h x s i:ℂ)) = F.graph l x e w s := by
  have he := F.sample_turn h l x (List.ofFn e) s 0
  rw [add_zero] at he
  rw [graph, he]
  rfl

theorem graph_bound (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hA : 0 < A)
    (h : t ≠ j) (l : Fin n → Fin 2) (x : Config 2 n) (e : Equiv.Perm (Fin n))
    (s b : ℝ) (hr : Cone.Range 3 R γ η (b*Complex.I))
    (ho : ∀ i k : Fin n, i < k → γ*η ≤ Shear.rotate h s x (e k) t - Shear.rotate h s x (e i) t)
    {w : ℝ} (hw : 0 ≤ w) :
    ‖F.graph l x e w (coord s b)‖ ≤ w * Cone.leg A γ η b ^ n := by
  rw [graph, coord, F.sample_turn h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  apply mul_le_mul_of_nonneg_left _ hw
  have hh : 0 ≤ γ*η := (mul_pos hr.hγ hr.hη).le
  have hu := F.sample_norm hν hA hr l (embed ∘ Shear.rotate h s x) e (by
    intro i k hi
    apply vertical_gap
    · simpa [embed] using hh.trans (ho i k hi)
    · simp [embed]
    · simp [embed]
    simp only [Function.comp_apply, embed, Complex.sub_re, Complex.ofReal_re]
    linarith only [ho i k hi, hh])
  simpa using hu

end Frame

theorem graph_signal (P : Frames ν R A) {d : ℕ} (h : t ≠ j) (l : Fin (2*d) → Fin 2)
    (x : Config 2 (2*d)) (e : Equiv.Perm (Fin (2*d))) (η s b : ℝ)
    (ho : StrictMono fun i => Shear.rotate h s x (e i) t) :
    (P t j h).graph l x e (weight d η) (coord s b) =
      weighted (signal P) d t j l (Shear.rotate h s x) b η := by
  rw [Frame.graph, coord, Frame.sample_turn _ h, weighted, signal_eq P h,
    ordered, axisOrder_eq ho, Frame.reading_list]

open Seam (targets samples)
open NonGaussian (betaChi)

variable {d : ℕ}

theorem chart (P : Frames ν R A) (hν : IsFreeBoundaryState betaChi ν)
    (hA : 0 < A) (ha : A ≤ N) (hN : 2000 ≤ N) (hR : exp (N^200) ≤ R)
    (hready : Seam.SampleReady 1000 N R) (hd : (d:ℝ) ≤ N)
    (h : t ≠ j) (l : Fin (2*d) → Fin 2) (x : Config 2 (2*d))
    (hη : cutoff R ≤ η) (hu : η ≤ 1) (hx : Gap t j η x)
    (hθ : Regular t j (gamma N/2) (Shear.rotate h θ x)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ s : ℝ, |s-θ| ≤ 2*(N^121)⁻¹ →
        Seam.Fits N R (targets h x s) (samples ν R (weight d η) l) (F s) ∧
        ‖F s - ((weight d η * pointMoment ν R l (Shear.rotate h s x):ℝ):ℂ)‖ ≤ exp (-(2*N^9)) ∧
        ∀ b : ℝ, |b| ≤ 4*N^16 → ‖F (coord s b)‖ ≤ exp (1000*N^17) ∧
          F (coord s b) = weighted (signal P) d t j l (Shear.rotate h s x) b η := by
  let e := axisOrder t (Shear.rotate h θ x)
  let w := weight d η
  let Q := P t j h
  have hp := (cutoff_pos ((Real.exp_pos _).trans_le hR)).trans_le hη
  have hn : ((2*d:ℕ):ℝ) ≤ 2*N := by push_cast; linarith only [hd]
  have hw : 0 ≤ w := by unfold w weight; positivity
  have hw' : w ≤ 1 := pow_le_one₀ hp.le hu
  have hm : ∀ b : ℝ, |b| ≤ 4*N^16 →
      w * Cone.leg A (gamma N/2) (η/2) b ^ (2*d) ≤ exp (1000*N^17) := by
    intro b hb
    unfold w
    rw [weight_eq]
    exact leg_disk hN hA ha hp hu hb hn
  obtain ⟨he,hr⟩ := Seam.coordinate_range hN hR hη hu
  have hz : |(0:ℝ)| ≤ 4*N^16 := by rw [abs_zero]; positivity
  refine ⟨Q.graph l x e w, Q.graph_holo _ _ _ _, ?_⟩
  intro s hs
  have ho := local_order h hN hx hθ hs
  have ht := Q.sampled hν hA (hr 0 (by simpa using hz)) he
    l (Shear.rotate h s x) e ho hw hw' hn hN hR (hm 0 hz)
  have hr' := Seam.Sampled.trace (h := h) (x := x) (s := s) ht hready
    (Q.graph_real h l x e w s)
  refine ⟨hr'.1, hr'.2, ?_⟩
  intro b hb
  have hbb := hr (b*Complex.I) (by simpa using hb)
  refine ⟨(Q.graph_bound hν hA h l x e s b hbb ho hw).trans (hm b hb), ?_⟩
  exact graph_signal P h l x e η s b fun i k hi =>
    sub_pos.mp ((mul_pos hbb.hγ hbb.hη).trans_le (ho i k hi))

theorem localCharts (A : ℝ) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ R : ℝ, exp (N^200) ≤ R → ∀ ν : Law,
      IsFreeBoundaryState betaChi ν → ∀ P : Frames ν R A,
      LocalCharts ν (signal P) R N 1000 := by
  filter_upwards [eventually_ge_atTop (2000:ℝ), eventually_ge_atTop A,
    Seam.sample_ready 1000] with N hN ha hready
  intro R hR ν hν P d _ hd t j h l x η hη hu hx θ σ hθ
  cases σ
  · exact chart P hν hA ha hN hR (hready R hR) hd h l x hη hu hx hθ
  have hx' : Gap j t η x := by
    intro i k hik
    rw [Shear.projection_swap]
    exact hx i k hik
  rw [Shear.rotate_swap] at hθ
  obtain ⟨F,hf,hf'⟩ := chart P hν hA ha hN hR (hready R hR) hd h.symm l x hη hu hx' hθ
  refine ⟨fun z => F (-z), hf.comp differentiable_id.neg, ?_⟩
  intro s hs
  obtain ⟨h₁,h₂,h₃⟩ := hf' (-s) (by rwa [neg_sub_neg,abs_sub_comm])
  have ht : targets h.symm x (-s) = targets h x s := by
    funext i
    exact congrArg (fun y : Config 2 (2*d) => y i.1 i.2) (Shear.rotate_swap h s x).symm
  rw [ht, Complex.ofReal_neg] at h₁
  rw [← Shear.rotate_swap h, Complex.ofReal_neg] at h₂
  refine ⟨h₁,h₂,?_⟩
  intro b hb
  have hc : coord (-s) (-b) = -coord s b := by unfold coord; push_cast; ring
  have he := h₃ (-b) (by rwa [abs_neg])
  rw [hc, ← Shear.rotate_swap h] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
