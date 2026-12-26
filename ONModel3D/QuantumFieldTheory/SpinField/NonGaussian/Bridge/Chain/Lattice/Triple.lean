module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.ReadingLimit

/-! Limits of windowed readings. Whenever the admissible configurations obey one bound, the box readings converge to the integral of the separated limiting word against the profiles. This covers words with separated supports and two legs with arbitrary windows at a distant double site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Harmonic (Label kernel norm_pos)
open Harmonic.Limit (Joint)
open Harmonic.Scale (Gap)
open Harmonic.Spatial (point point_dist Lift)
open Qualification (amplitude amplitude_pos)
open scoped Topology
variable {κ l ι : Type} [Fintype κ] [Fintype l] [DecidableEq κ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {L : ℕ} {p : κ → Point 2 → ℝ} {q : κ ⊕ l → Label} {M η K t : ℝ} {f : Filter ι} {v : ι → ℕ}
  {z : ι → l → Site} {Z : l → Point 2} {a b ψ : Point 2 → ℝ}
  {F : Critical.Spacing → SpinConfiguration 2 → Field 2}

/-- Bounded admissible configurations suffice for convergence of the smeared and boxed readings. -/
theorem bounded_limit [f.NeBot] (h : Joint ν η f v) (hc : ∀ k, Continuous (p k)) (hp : ∀ k, Bump (p k) M L)
    (q : κ ⊕ l → Label) (hz : Lift f v z Z) (hZ : Function.Injective Z) (hK : 0 ≤ K)
    (hb : ∀ᶠ i in f, ∀ x : κ → Site, (∀ k, p k (point (v i) (x k)) ≠ 0) →
      kernel ν (2^(v i)) q (Sum.elim x (z i)) ≤ K) :
    Integrable (fun X => weighted ν f v p q (Sum.elim X Z)) ∧
    Tendsto (fun i => smear ν (v i) p q (z i)) f (𝓝 (∫ X, weighted ν f v p q (Sum.elim X Z))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, ∀ᶠ Λ : Finset Site in atTop, ∀ y : l → ↥Λ, (∀ j, (y j).val = z i j) →
      |reading Λ ν (v i) p q y / Harmonic.norm ν (2^(v i)) (q ∘ Sum.inr) -
        ∫ X, weighted ν f v p q (Sum.elim X Z)| ≤ ε := by
  obtain ⟨h₁,h₂⟩ := smear_limit h (Nat.cast_nonneg L) hc (fun k => (hp k).support) q hz hZ
    (B := fun _ => K) (integrableOn_const (measure_closedBall_lt_top.ne)) (fun _ => hK)
    (hb.mono fun i hi X _ _ hX => hi _ hX)
  refine ⟨h₁,h₂,fun ε he => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp h₂ (ε/2) (half_pos he)] with i hi
  filter_upwards [reading_limit (n := v i) h.free hp (q := q) (z i) (half_pos he)] with Λ hΛ y hy
  have h₃ := hΛ y hy
  rw [Real.dist_eq] at hi
  exact (abs_sub_le _ (smear ν (v i) p q (z i)) _).trans (by linarith only [h₃,hi])

/-- Words with separated supports and separated fixed sites. -/
theorem separated_limit_on {P : ℕ → Prop} [f.NeBot] (h : Joint ν η f v) (hw : Long.Profile.Scope ν η P)
    (hv : ∀ᶠ i in f, P (v i)) (_hη : 0 < η) (hη' : η < 1/8)
    (ht : 0 < t) (hc : ∀ k, Continuous (p k)) (hp : ∀ k, Bump (p k) M L)
    (q : κ ⊕ l → Label) (hz : Lift f v z Z) (hZ : Function.Injective Z)
    (hs : ∀ᶠ i in f, ∀ x : κ → Site, (∀ k, p k (point (v i) (x k)) ≠ 0) →
      Gap (Sum.elim x (z i)) (t*(2:ℝ)^(v i))) :
    Integrable (fun X => weighted ν f v p q (Sum.elim X Z)) ∧
    Tendsto (fun i => smear ν (v i) p q (z i)) f (𝓝 (∫ X, weighted ν f v p q (Sum.elim X Z))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, ∀ᶠ Λ : Finset Site in atTop, ∀ y : l → ↥Λ, (∀ j, (y j).val = z i j) →
      |reading Λ ν (v i) p q y / Harmonic.norm ν (2^(v i)) (q ∘ Sum.inr) -
        ∫ X, weighted ν f v p q (Sum.elim X Z)| ≤ ε := by
  obtain ⟨C,hC,hcon⟩ := hw.control h.free hη'
  obtain ⟨K,hK,hb⟩ := separated_le_on h.free hcon hC (lt_min ht one_pos) (min_le_right t 1) (κ ⊕ l)
  refine bounded_limit h hc hp q hz hZ (zero_le_one.trans hK) ?_
  filter_upwards [h.grows.eventually hb,hv,hs] with i h₁ h₂ h₃ x hx
  rw [kernel,div_le_iff₀ (norm_pos h.free _ _)]
  exact h₁ h₂ _ (fun j k hjk => (mul_le_mul_of_nonneg_right (min_le_left t 1) (by positivity)).trans (h₃ x hx j k hjk)) q

theorem separated_limit [f.NeBot] (h : Joint ν η f v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (hc : ∀ k, Continuous (p k)) (hp : ∀ k, Bump (p k) M L)
    (q : κ ⊕ l → Label) (hz : Lift f v z Z) (hZ : Function.Injective Z)
    (hs : ∀ᶠ i in f, ∀ x : κ → Site, (∀ k, p k (point (v i) (x k)) ≠ 0) →
      Gap (Sum.elim x (z i)) (t*(2:ℝ)^(v i))) :
    Integrable (fun X => weighted ν f v p q (Sum.elim X Z)) ∧
    Tendsto (fun i => smear ν (v i) p q (z i)) f (𝓝 (∫ X, weighted ν f v p q (Sum.elim X Z))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, ∀ᶠ Λ : Finset Site in atTop, ∀ y : l → ↥Λ, (∀ j, (y j).val = z i j) →
      |reading Λ ν (v i) p q y / Harmonic.norm ν (2^(v i)) (q ∘ Sum.inr) -
        ∫ X, weighted ν f v p q (Sum.elim X Z)| ≤ ε :=
  separated_limit_on h (Long.Profile.Scope.of_vanishing h.free hF hW hη hη') h.selected
    hη hη' ht hc hp q hz hZ hs

/-- Two positive smeared legs and a fixed negative double. -/
def crossLabel : Fin 2 ⊕ Unit → Label := Sum.elim ![.plus,.plus] fun _ => .doubleMinus

/-- The word with two legs at one double in natural units. -/
theorem cross_kernel (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (x : Fin 2 → Site) (y : Unit → Site) :
    kernel ν R crossLabel (Sum.elim x y) = vertex ν (x 0) (x 1) (y ()) / (axial ν R * amplitude ν R) := by
  have h₁ : Harmonic.value ν crossLabel (Sum.elim x y) = vertex ν (x 0) (x 1) (y ()) := by
    rw [Harmonic.value,Harmonic.product,Fintype.prod_sum_type,Fin.prod_univ_two,Fintype.prod_unique,vertex,div_eq_mul_inv]
    rfl
  have h₂ : Harmonic.norm ν R crossLabel = axial ν R * amplitude ν R := by
    rw [Harmonic.norm,Harmonic.scale,Fintype.prod_sum_type,Fin.prod_univ_two,Fintype.prod_unique]
    change Real.sqrt _*Real.sqrt _*_ = _
    rw [Real.mul_self_sqrt (Threshold.axial_pos hν R).le]
    rfl
  rw [kernel,h₁,h₂]

/-- The three-point reading of two arbitrary leg windows at a distant double site. -/
theorem cross_limit_on {P : ℕ → Prop} [f.NeBot] (h : Joint ν η f v) (hw : Long.Profile.Scope ν η P)
    (hv : ∀ᶠ i in f, P (v i)) (hη : 0 < η) (hη' : η < 1/8)
    (ht : 0 < t) (hca : Continuous a) (hcb : Continuous b)
    (ha : Bump a M L) (hb : Bump b M L) {x : ι → Site} {X : Point 2}
    (hx : Tendsto (fun i => point (v i) (x i)) f (𝓝 X))
    (hsa : ∀ Y, a Y ≠ 0 → t ≤ dist Y X) (hsb : ∀ Y, b Y ≠ 0 → t ≤ dist Y X) :
    Integrable (fun Y : Fin 2 → Point 2 => weighted ν f v ![a,b] crossLabel (Sum.elim Y fun _ => X)) ∧
    Tendsto (fun i => smear ν (v i) ![a,b] crossLabel fun _ => x i) f
      (𝓝 (∫ Y : Fin 2 → Point 2, weighted ν f v ![a,b] crossLabel (Sum.elim Y fun _ => X))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, ∀ᶠ Λ : Finset Site in atTop, ∀ y : Unit → ↥Λ, (∀ j, (y j).val = x i) →
      |reading Λ ν (v i) ![a,b] crossLabel y / Harmonic.norm ν (2^(v i)) (crossLabel ∘ Sum.inr) -
        ∫ Y : Fin 2 → Point 2, weighted ν f v ![a,b] crossLabel (Sum.elim Y fun _ => X)| ≤ ε := by
  have hν := h.free
  obtain ⟨N,hN⟩ := exists_nat_ge (‖X‖+1)
  let L' := max L N
  obtain ⟨K,hK,hbound⟩ := vertex_bound_on h hw hv hη hη' (half_pos ht) L'
  refine bounded_limit h (fun k => by fin_cases k <;> assumption) (fun k => by fin_cases k <;> assumption)
    crossLabel (z := fun i _ => x i) (Z := fun _ => X) (fun _ => hx) (fun _ _ _ => rfl) hK.le ?_
  filter_upwards [hbound,Metric.tendsto_nhds.mp hx (min (t/2) 1) (lt_min (half_pos ht) one_pos)] with i e₁ e₂ y hy
  have hp : (0:ℝ) < 2^(v i) := by positivity
  have hG := mul_pos (Threshold.axial_pos hν (2^(v i))) (amplitude_pos hν (2^(v i)))
  rw [cross_kernel hν,div_le_iff₀ hG]
  have hy₀ : a (point (v i) (y 0)) ≠ 0 := hy 0
  have hy₁ : b (point (v i) (y 1)) ≠ 0 := hy 1
  have hbox {w : Site} (hw : w ∈ box (L*2^(v i))) : w ∈ box (L'*2^(v i)) := by
    refine Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp hw).trans ?_)
    exact_mod_cast Nat.mul_le_mul_right _ (le_max_left L N)
  have hxb : x i ∈ box (L'*2^(v i)) := by
    have h₁ : ‖point (v i) (x i)‖ ≤ L' := by
      have h₂ := norm_sub_norm_le (point (v i) (x i)) X
      rw [← dist_eq_norm] at h₂
      have h₃ := e₂.trans_le (min_le_right _ _)
      have h₄ : (N:ℝ) ≤ L' := by exact_mod_cast le_max_right L N
      linarith only [h₂,h₃,h₄,hN]
    rw [Harmonic.Volume.snap_norm,div_le_iff₀ hp] at h₁
    exact Critical.mem_box_norm.mpr (h₁.trans_eq (by push_cast; rfl))
  have hfar {w : Site} (hw : t ≤ dist (point (v i) w) X) : t/2*(2:ℝ)^(v i) ≤ dist w (x i) := by
    have h₁ := dist_triangle (point (v i) w) (point (v i) (x i)) X
    have h₂ := e₂.trans_le (min_le_left _ _)
    rw [← le_div_iff₀ hp,← point_dist]
    linarith only [h₁,h₂,hw]
  exact e₁ _ (hbox (ha.lattice hy₀)) _ (hbox (hb.lattice hy₁)) _ hxb (hfar (hsa _ hy₀)) (hfar (hsb _ hy₁))

theorem cross_limit [f.NeBot] (h : Joint ν η f v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (hca : Continuous a) (hcb : Continuous b)
    (ha : Bump a M L) (hb : Bump b M L) {x : ι → Site} {X : Point 2}
    (hx : Tendsto (fun i => point (v i) (x i)) f (𝓝 X))
    (hsa : ∀ Y, a Y ≠ 0 → t ≤ dist Y X) (hsb : ∀ Y, b Y ≠ 0 → t ≤ dist Y X) :
    Integrable (fun Y : Fin 2 → Point 2 => weighted ν f v ![a,b] crossLabel (Sum.elim Y fun _ => X)) ∧
    Tendsto (fun i => smear ν (v i) ![a,b] crossLabel fun _ => x i) f
      (𝓝 (∫ Y : Fin 2 → Point 2, weighted ν f v ![a,b] crossLabel (Sum.elim Y fun _ => X))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, ∀ᶠ Λ : Finset Site in atTop, ∀ y : Unit → ↥Λ, (∀ j, (y j).val = x i) →
      |reading Λ ν (v i) ![a,b] crossLabel y / Harmonic.norm ν (2^(v i)) (crossLabel ∘ Sum.inr) -
        ∫ Y : Fin 2 → Point 2, weighted ν f v ![a,b] crossLabel (Sum.elim Y fun _ => X)| ≤ ε :=
  cross_limit_on h (Long.Profile.Scope.of_vanishing h.free hF hW hη hη') h.selected
    hη hη' ht hca hcb ha hb hx hsa hsb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
