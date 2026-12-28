module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Soft
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Coordinate

/-! A single subsequence realizes all dyadic exterior records. A zero
singlet coordinate forces every limiting angular reading to vanish
by the same response minor, without a choice of the limiting sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Filter MeasureTheory
open scoped Topology

variable {L : ℕ → Row} {G : ℝ → ℝ} {H A : Dipole} {r S z : ℕ → ℝ}
  {e a N T x : ℝ}

def angular (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (r S z : ℕ → ℝ)
    (j : ℕ) (q : Level) (i : ℕ) : ℝ :=
  pairing (L i).state (layer L G H r S z j 1 i)
    (score (layer L G H r S z j 64 i) q.property)

theorem Holds.angular_le (h : Holds L G H A r S z e a N T)
    (hn : ∀ᶠ i in atTop, 3 ≤ (L i).n) (hH : H.Inside)
    (hS : Tendsto S atTop atTop) (hr : ∀ i, 1 ≤ r i)
    (hs : Tendsto (fun i => r i / S i) atTop (𝓝 0))
    (j : ℕ) (q : Level) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, a/2 * |angular L G H r S z j q i| ≤
      N * |reading L G H A r S z j i| + ε := by
  filter_upwards [h j ε hε,hn,Magnify.small_radius hS hr hs j] with i hi hn' hu
  let u := radius j (S i)
  let Y := score (layer L G H r S z j 64 i) q.property
  have hx : 0 ≤ u := (zero_le_one.trans hu.1).trans hu.2
  have hv := (L i).prediction_depends G hH hn' hu.1
    (hu.2.trans (le_mul_of_one_le_left hx (by norm_num : (1:ℝ) ≤ 64)))
  have hy : angle (L i) u Y := by
    refine ⟨?_,score_bound _ q.property⟩
    intro σ τ he
    exact congrArg (fun v => z i * v / (|z i*v| + q.val)) (hv he)
  change a/2 * |pairing (L i).state (z i • (L i).prediction G H (r i) (1*u)) Y| ≤ _
  rw [one_mul, wall_pair (L i) G H (r i) (z i) hx hy]
  exact hi.upper _ hy

private theorem observe {u v : ℕ → ℝ} {w y : ℝ}
    (ha : 0 < a) (hu : Tendsto u atTop (𝓝 (w*x))) (hv : Tendsto v atTop (𝓝 y))
    (h : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, a/2 * |v i| ≤ N * |u i| + ε) :
    ∃ f : ℝ →L[ℝ] ℝ, Tendsto v atTop (𝓝 (f x)) := by
  by_cases hx : x = 0
  · have he : a/2 * |y| ≤ N * |w*x| := by
      apply le_of_forall_pos_le_add
      intro ε hε
      exact le_of_tendsto_of_tendsto (hv.abs.const_mul (a/2))
        ((hu.abs.const_mul N).add_const ε) (h ε hε)
    rw [hx,mul_zero,abs_zero,mul_zero] at he
    have hy : y = 0 := by
      by_contra hn
      exact (mul_pos (half_pos ha) (abs_pos.mpr hn)).not_ge he
    exact ⟨0,by simpa [hy] using hv⟩
  exact ⟨Mirror.scalar (y/x),by rwa [Mirror.apply_scalar,div_mul_cancel₀ _ hx]⟩

theorem Holds.records (h : Holds L G H A r S z e a N T) (ha : 0 < a)
    (hn : ∀ᶠ i in atTop, 3 ≤ (L i).n) (hH : H.Inside)
    (hS : Tendsto S atTop atTop) (hr : ∀ i, 1 ≤ r i)
    (hs : Tendsto (fun i => r i / S i) atTop (𝓝 0))
    (hx : Tendsto (measured L G H A r S z 1) atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ, ∀ t : ℝ, ∀ ht : 0 < t,
      Record (Row.state ∘ L ∘ φ) (layer (L ∘ φ) G H (r ∘ φ) (S ∘ φ) (z ∘ φ) j 1)
        (fun i => score (layer (L ∘ φ) G H (r ∘ φ) (S ∘ φ) (z ∘ φ) j 64 i) ht) x := by
  let v (p : ℕ × Level) := angular L G H r S z p.1 p.2
  have hb (p : ℕ × Level) : ∃ B : ℝ, ∀ᶠ i in atTop, |v p i| ≤ B := by
    let b := N * |power e p.1*x| + 1
    refine ⟨(b+1)/(a/2),?_⟩
    have hu := ((h.inward ha hx p.1).abs.const_mul N).add_const 1
    filter_upwards [h.angular_le hn hH hS hr hs p.1 p.2 zero_lt_one,
      hu.eventually_le_const (lt_add_one _)] with i hi ht
    exact (le_div_iff₀' (half_pos ha)).mpr (hi.trans ht)
  obtain ⟨φ,g,hφ,hg⟩ := collect v hb
  refine ⟨φ,hφ,fun j _ ht => dense (fun q => ?_) ht⟩
  exact observe ha ((h.inward ha hx j).comp hφ.tendsto_atTop) (hg (j,q))
    (fun ε hε => hφ.tendsto_atTop.eventually (h.angular_le hn hH hS hr hs j q hε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
