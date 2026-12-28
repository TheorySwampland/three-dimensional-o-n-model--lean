module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Transport

/-! The two uses of the fixed-angle limit. At a quiet time, shifting
the observation in both directions identifies the complete limiting
orbit. At an arbitrary time, the two shifts give cofinal visits. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- The iterated limit of each fixed time shift of the table lies
between the potential values at the extreme allowed time labels. -/
def AngularLimit (Y : ℝ → X) (K : Set X) (S : ℝ → X → X) (m : X → ℝ)
    (M : ℕ → ℝ → ℝ) : Prop :=
  ∃ R : ℝ, ∀ (t : ℕ → ℝ) (P : X), P ∈ K → Tendsto t atTop atTop →
    Tendsto (Y ∘ t) atTop (𝓝 P) → ∀ u : ℝ, ∃ a : ℝ,
      Window.ReadingLimit M t u a ∧ m (S (u - R) P) ≤ a ∧ a ≤ m (S (u + R) P)

variable {Y : ℝ → X} {K F O : Set X} {S : ℝ → X → X} {m δ : X → ℝ}
  {M : ℕ → ℝ → ℝ} {T L e w : ℕ → ℝ} {D : ℝ}

namespace AngularLimit

/-- A quiet window at one moving angle forces the intrinsic potential
to be constant on the entire orbit, even without pointwise convergence
of the table at any fixed angle. -/
theorem quiet (h : AngularLimit Y K S m M) (hc : Trajectory Y K)
    (hi : Increment K S m δ) (ht : Window.Transport M T w D)
    (hr : Tendsto (fun i => L i - D * i) atTop atTop) :
    Quiet Y M T L (equality K S δ) m := by
  obtain ⟨R, hR⟩ := h
  intro k t P q hk htime hlate hw hP
  have hK := (hc.mem P).mpr ⟨t, htime, hP⟩
  have hband (u : ℝ) : m (S (u - R) P) ≤ q ∧ q ≤ m (S (u + R) P) := by
    obtain ⟨a, ha, hb⟩ := hR t P hK htime hP u
    exact ha.unique (ht.reading hr hk hlate hw u) ▸ hb
  have hconst (s : ℝ) : m (S s P) = q := by
    have hle := (hband (s + R)).1
    have hge := (hband (s - R)).2
    rw [add_sub_cancel_right] at hle
    rw [sub_add_cancel] at hge
    exact le_antisymm hle hge
  exact ⟨hi.equality_of_constant hK hconst, (hi.value_zero hK).symm.trans (hconst 0)⟩

/-- Shift a lower realization to the past and an upper realization
to the future. Each fixed table can then be read first high and later
low, beyond any prescribed bound. -/
theorem visits (h : AngularLimit Y K S m M) (hc : Trajectory Y K)
    (hi : Increment K S m δ) {P Q : X} (hP : P ∈ K) (hQ : Q ∈ K)
    {a b : ℝ} (hlo : m P < a) (hhi : b < m Q) :
    ∀ᶠ k in atTop, (∃ᶠ s in atTop, b < M k s) ∧ ∃ᶠ s in atTop, M k s < a := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨s, hs, hsP⟩ := (hc.mem P).mp hP
  obtain ⟨t, ht, htQ⟩ := (hc.mem Q).mp hQ
  obtain ⟨x, hx, _, hxP⟩ := hR s P hP hs hsP (-R)
  obtain ⟨y, hy, hyQ, _⟩ := hR t Q hQ ht htQ R
  rw [neg_add_cancel, hi.value_zero hP] at hxP
  rw [sub_self, hi.value_zero hQ] at hyQ
  exact Window.visits hs ht hx hy (hxP.trans_lt hlo) (hhi.trans_le hyQ)

/-- Endpoint nondecrease may be available only in one neighborhood of
the equality fields. It still enforces a common value on every cluster. -/
theorem constant (h : AngularLimit Y K S m M) (hc : Trajectory Y K)
    (hi : Increment K S m δ) (ht : Window.Transport M T w D)
    (hr : Tendsto (fun i => L i - D * i) atTop atTop) (hs : Tables M T L e)
    (hf : equality K S δ ⊆ F) (hO : ∀ P ∈ F, O ∈ 𝓝 P) (hm : Nondecreasing Y F O m) :
    ∃ q : ℝ, ∀ P ∈ K, m P = q := by
  have hw : Quiet Y M T L F m := by
    intro k t P q hk ht' hl hflat hP
    obtain ⟨he, hv⟩ := h.quiet hc hi ht hr k t P q hk ht' hl hflat hP
    exact ⟨hf he, hv⟩
  have hle (P Q : X) (hP : P ∈ K) (hQ : Q ∈ K) : m P ≤ m Q := by
    by_contra! hlt
    obtain ⟨q, hq, hq'⟩ := exists_between hlt
    obtain ⟨a, ha, ha'⟩ := exists_between hq
    obtain ⟨b, hb, hb'⟩ := exists_between hq'
    exact hs.no_drop hc hw hO hm ha' hb (h.visits hc hi hQ hP ha hb')
  obtain ⟨Q, hQ⟩ := hc.nonempty
  exact ⟨m Q, fun P hP => le_antisymm (hle P Q hP hQ) (hle Q P hQ hP)⟩

end AngularLimit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
