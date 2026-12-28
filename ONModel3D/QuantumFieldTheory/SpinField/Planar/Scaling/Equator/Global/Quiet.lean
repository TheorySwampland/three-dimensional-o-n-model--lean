module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Definition
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! A single positive band width forces the entire trimmed passage
into the neighborhood where the square estimate applies. This width
is chosen before either inner integer time. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- Identification at quiet windows on any subsequence of tables.
The threshold leaves two full window radii on the left. -/
def Quiet (Y : ℝ → X) (M : ℕ → ℝ → ℝ) (T L : ℕ → ℝ) (F : Set X) (m : X → ℝ) : Prop :=
  ∀ (k : ℕ → ℕ) (t : ℕ → ℝ) (P : X) (q : ℝ),
    Tendsto k atTop atTop → Tendsto t atTop atTop →
    (∀ᶠ i in atTop, T (k i) + 2 * L (k i) ≤ t i) →
    Window.Flat (M ∘ k) (L ∘ k) t q →
    Tendsto (Y ∘ t) atTop (𝓝 P) → P ∈ F ∧ m P = q

variable {Y : ℝ → X} {M : ℕ → ℝ → ℝ} {T L e : ℕ → ℝ} {K F O : Set X} {m : X → ℝ}

namespace Quiet

/-- Any sufficiently late window lying in a fixed narrow band about q
is centered at a field in O. Neither the table index nor the center
needs to be bounded in terms of the other. -/
theorem uniform (h : Quiet Y M T L F m) (hc : Trajectory Y K)
    (hO : ∀ P ∈ F, O ∈ 𝓝 P) (q : ℝ) :
    ∃ d > (0 : ℝ), ∃ N : ℕ, ∀ k ≥ N, ∀ t ≥ (N : ℝ), T k + 2 * L k ≤ t →
      (∀ u : ℝ, |u - t| ≤ L k → |M k u - q| ≤ d) → Y t ∈ O := by
  by_contra! hn
  obtain ⟨ε, _, hε, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose k hk t ht hlate hband hbad using fun n => hn (ε n) (hε n) n
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have htt : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have hw : Window.Flat (M ∘ k) (L ∘ k) t q := by
    intro r hr
    filter_upwards [hz.eventually_lt_const hr] with n hn' u hu
    exact (hband n u hu).trans_lt hn'
  obtain ⟨j, P, hj, hP⟩ := hc.compact t htt
  have hj' := hj.tendsto_atTop
  have hF := (h (k ∘ j) (t ∘ j) P q (hkt.comp hj') (htt.comp hj')
    (Eventually.of_forall fun i => hlate (j i)) (hw.comp hj') hP).1
  obtain ⟨n, hn'⟩ := (hP.eventually_mem (hO P hF)).exists
  exact hbad (j n) hn'

/-- Quiet integer endpoints inside the same long real visit may not
come with reversed limiting levels. -/
theorem compare (h : Quiet Y M T L F m) (hc : Trajectory Y K)
    (hm : Nondecreasing Y F O m) {p r : ℕ → ℕ} {u v : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto u atTop atTop)
    (hstay : ∀ᶠ i in atTop, T i + 2 * L i ≤ u i ∧ p i ≤ r i ∧
      ∀ s ∈ Icc (u i) (v i), Y s ∈ O)
    (hp : Tendsto (fun i => (p i : ℝ) - u i) atTop atTop)
    (hr : Tendsto (fun i => v i - (r i : ℝ)) atTop atTop)
    (ha : Window.Flat M L (fun i => p i) a)
    (hb : Window.Flat M L (fun i => r i) b) : a ≤ b := by
  have hup : ∀ᶠ i in atTop, u i ≤ (p i : ℝ) :=
    (hp.eventually_ge_atTop 0).mono fun _ hi => sub_nonneg.mp hi
  have hpr : ∀ᶠ i in atTop, (p i : ℝ) ≤ r i :=
    hstay.mono fun _ hi => Nat.cast_le.mpr hi.2.1
  have hp' := tendsto_atTop_mono' atTop hup hu
  have hr' := tendsto_atTop_mono' atTop hpr hp'
  obtain ⟨P, _, Q, _, k, hk, hP, hQ⟩ := hc.pair hp' hr'
  have ht := hk.tendsto_atTop
  have hlate := (hstay.and hup).mono fun i hi => hi.1.1.trans hi.2
  obtain ⟨hPF, hPa⟩ := h k _ P a ht (hp'.comp ht) (ht.eventually hlate) (ha.comp ht) hP
  obtain ⟨hQF, hQb⟩ := h k _ Q b ht (hr'.comp ht)
    (ht.eventually ((hlate.and hpr).mono fun _ hi => hi.1.trans hi.2)) (hb.comp ht) hQ
  rw [← hPa, ← hQb]
  exact hm (p ∘ k) (r ∘ k) (u ∘ k) (v ∘ k) P Q hPF hQF (hu.comp ht)
    (ht.eventually (hstay.mono fun _ hi => hi.2)) (hp.comp ht) (hr.comp ht) hP hQ

end Quiet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
