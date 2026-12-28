module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Exception
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-! Apply the high-moment comparison to all subrecords in a polynomial
box throughout the logarithmic window, with a common mesh threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

open Real

variable {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι} {a w : ι → ℝ}
    {M B : ℕ} {L : ℝ} {y : ι → ℤ → E} {u : ι → ℤ → ℝ}

theorem PositiveScale.window_top (h : PositiveScale l a) : Tendsto (window a) l atTop := by
  have ht : Tendsto a l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨h.zero, h.pos⟩
  exact tendsto_atTop_add_const_left _ 1
    (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht))

theorem PositiveScale.spatial (h : PositiveScale l a) (b : ι → ℝ) (m : ℕ)
    (hb : ∀ᶠ s in l, b s ≤ window a s ^ m)
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ s in l, b s ≤ exp (δ * window a s) := by
  have he := (isLittleO_pow_exp_pos_mul_atTop m hδ).comp_tendsto h.window_top
  filter_upwards [hb, he.bound zero_lt_one] with s hs hu
  rw [Function.comp_apply, Function.comp_apply, one_mul, Real.norm_of_nonneg (exp_pos _).le] at hu
  exact hs.trans ((le_abs_self _).trans hu)

/-- A finite record and the layer and box in which it was read. -/
structure Report where
  layer : ℤ
  width : ℕ
  data : Pair

/-- On each layer, a common strong distance controls all records at
each requested moment order, with one polynomial spatial weight. -/
def LocalReports (l : Filter ι) (w : ι → ℝ) (M : ℕ) (y : ι → ℤ → E)
    (u : ι → ℤ → ℝ) (L : ℝ) (B : ℕ) (P : ι → Set Report) : Prop :=
  let a := scale (fun s => y s 0) w M
  let r := fun s => L * window a s
  (∀ᶠ s in l, ∀ z ∈ P s, (z.layer.natAbs : ℝ) ≤ r s ∧
    (1 + z.width : ℝ) ≤ window a s ^ B) ∧
  ∀ n : ℕ, 2 ≤ n → ∃ (m : ℕ) (d : ι → ℤ → ℝ), Local l r y u d M ∧
    ∀ᶠ s in l, ∀ z ∈ P s, 0 ≤ d s z.layer ∧
      z.data.moment n ≤ ((1 + z.width : ℝ) ^ m * d s z.layer) ^ n

theorem Envelope.pull {κ : Type*} {l' : Filter κ} {f : κ → ι}
    {r : ι → ℝ} (h : Envelope l r a u) (hf : Tendsto f l' l) :
    Envelope l' (fun i => r (f i)) (fun i => a (f i)) (fun i => u (f i)) := by
  intro δ hδ
  obtain ⟨C, hc, he⟩ := h δ hδ
  exact ⟨C, hc, hf.eventually he⟩

private abbrev Visit (P : ι → Set Report) := Σ s, ↥(P s)

variable {P : ι → Set Report}

/-- Uniformly over every admissible finite box and subtable, obtain the
arbitrary-power probability bound for the logarithmic ratio. No union
over the alphabet is used. -/
theorem LocalReports.exceptional (h : LocalReports l w M y u L B P)
    (hL : 0 < L) (hM : 0 < M) (hs : Small l (fun s => y s 0) w)
    (hw : ∀ᶠ s in l, 0 < w s)
    (hu : Envelope l (fun s => L * window (scale (fun s => y s 0) w M) s)
      w (fun s j => |u s j|)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (R : ℕ) :
    ∀ᶠ s in l, ∀ z ∈ P s,
      z.data.mass (scale (fun t => y t 0) w M s ^ (1-ε)) ≤
        scale (fun t => y t 0) w M s ^ R := by
  let a := scale (fun t => y t 0) w M
  let proj : Visit P → ι := Sigma.fst
  let r : Visit P → Report := fun v => v.2.val
  let F := comap proj l
  have hproj : Tendsto proj F l := tendsto_comap
  have ha := hs.positive hw hM
  have ha' : PositiveScale F (fun v => a (proj v)) :=
    ⟨hproj.eventually ha.pos, ha.zero.comp hproj⟩
  obtain ⟨hsize, hbound⟩ := h
  have hj := (hproj.eventually hsize).mono (fun v hv => hv (r v) v.2.property)
  have hp : LocalMoments F (fun v => a (proj v)) (fun v => (r v).data) := by
    intro n hn δ hδ
    obtain ⟨m, d, hd, hm⟩ := hbound n hn
    have he := (hd.compare hM (hs.nonneg.and (hs.speed.eventually_le_const zero_lt_one))
      hu).pull hproj
    let b : Visit P → ℝ := fun v => (1 + (r v).width : ℝ) ^ m
    have hb : ∀ᶠ v in F, b v ≤ window (fun v => a (proj v)) v ^ (B*m) := by
      filter_upwards [hj] with v hv
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hv.2 m
    refine he.local_moment (P := fun v => (r v).data) (j := fun v => (r v).layer)
      hL ha' (hj.mono fun _ hv => hv.1) (ha'.spatial b _ hb) ?_ hδ
    filter_upwards [hproj.eventually hm] with v hv
    have hur := hv (r v) v.2.property
    exact ⟨hur.1, by unfold b; positivity, hur.2⟩
  have hr := eventually_comap.mp (hp.exceptional ha' hε hε' R)
  filter_upwards [hr] with s hsr
  exact fun z hz => hsr ⟨s, z, hz⟩ rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
