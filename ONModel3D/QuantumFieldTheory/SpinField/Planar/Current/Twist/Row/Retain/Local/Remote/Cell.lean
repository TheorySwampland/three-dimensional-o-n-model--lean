module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Grain

/-! The supremum of the residence clocks is bounded by summing
their high moments over disjoint blocks. The same tolerance works
for each terminal site of the whole panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain Relative
open Bridge.Marked (stay)
open Bridge.Chain.Adaptive (tile tiles tile_sub sup_pow_le)
open Long.Cone.Order (final final_law)
open Relative.Probe (frame base)
open Arrival
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {p A : ℝ}

theorem Fit.high_moment (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p)
    (hp' : p < 3) (hM : 16 ≤ M) {S : Arrival} {v : ℕ} (hs' : Fit ν p A M S v) :
    Retain.Local.Grain ν p (Retain.Weak.grain hν hp hp').choose
      (Retain.Weak.grain hν hp hp').choose_spec.choose S v := by
  have h := (Retain.Weak.grain hν hp hp').choose_spec.choose_spec.2.2.2
  have hs := hs'.ready.mono hM
  have hpr := hs'.small hν hp hp'
  intro o l hb a b hbp
  have hr (z : Site) (hz : z ∈ frame S.o v) := hs.right z (panel_subset le_rfl hz)
  have hc (z : Site) (hz : z ∈ frame S.o v) := hs.clock z (panel_subset le_rfl hz)
  obtain ⟨f,w,_,he,hflow⟩ := Mark.flow S.graph hs.nonneg hs.upper S.loc S.P
    (frame S.o v) hr hc a
  let _ : ∀ t, IsFiniteMeasure (family S.graph S.q a f t) :=
    fun _ => Marked.law_finite _ _ _ hs.nonneg
  have hbt := mem_panel.mp hbp
  have hfb : f (S.loc b) = b := (he _ hbt).trans (hs.left b (panel_subset le_rfl hbt))
  have hi : Set.InjOn S.P (block o l) := fun x hx y hy hxy =>
    (hr x (hb hx)).symm.trans ((congrArg S.loc hxy).trans (hr y (hb hy)))
  have hf (x : Site) (hx : x ∈ block o l) := he x (hb hx)
  have hcell := (h (5+v)).choose_spec.2 (o := Relative.Probe.base S.o v) le_rfl
    hflow (Mark.interior_approx S.graph he hpr) hb (S.loc b) hbt
  rw [Margin.total_power S.graph hs.nonneg hs.upper hf hi,
    ← Mark.mass_image S.graph hs.nonneg a hf hi]
  refine ENNReal.ofReal_le_ofReal ?_
  have hμ : family S.graph S.q a f (S.loc b) = Marked.law S.graph S.q a b := by
    rw [Relative.family,hfb]
  rw [hμ] at hcell
  exact hcell

theorem cell_moment (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p)
    (hp' : p < 3) (hM : 16 ≤ M) :
    ∃ (m : ℕ) (C : ℝ), 2 ≤ m ∧ 3 < (3-p)*m ∧ 0 < C ∧
      ∀ (S : Arrival) (v i n : ℕ) {σ τ : S.I → ℝ≥0∞},
        Fit ν p A M S v → i+n=5+v → (∀ b, b ∉ S.panel v → τ b = 0) →
        final S.graph σ [] τ (fun s => cellMax S (base S.o v) i n s ^ m) S.q ≤
          ∑ a, σ a * ((∑ b, τ b) * ENNReal.ofReal (C * Relative.scale ν p m i *
            ∑ x ∈ S.panel v, response S.graph S.q a x)) := by
  let m := (Retain.Weak.grain hν hp hp').choose
  let C := (Retain.Weak.grain hν hp hp').choose_spec.choose
  have hm : 2 ≤ m := (Retain.Weak.grain hν hp hp').choose_spec.choose_spec.1
  have h₁ : 3 < (3-p)*m := (Retain.Weak.grain hν hp hp').choose_spec.choose_spec.2.1
  have hC : 0 < C := (Retain.Weak.grain hν hp hp').choose_spec.choose_spec.2.2.1
  refine ⟨m,C,hm,h₁,hC,?_⟩
  intro S v i n σ τ h hin hτ
  let o := base S.o v
  have hin' {g : Site} (hg : g ∈ tiles n) : tile o i g ⊆ frame S.o v := by
    rw [frame,← hin]
    exact tile_sub hg
  have hc {g : Site} (hg : g ∈ tiles n) : cell S o i g = (tile o i g).image S.P := by
    ext x
    rw [mem_cell,Finset.mem_image]
    refine ⟨fun hx => ⟨_,hx,h.ready.left x (panel_subset hM (hin' hg hx))⟩,?_⟩
    rintro ⟨y,hy,rfl⟩
    rwa [h.ready.right y (panel_subset hM (hin' hg hy))]
  have hs (g : Site) (hg : g ∈ tiles n) (a b : S.I) (hb : b ∈ S.panel v) :
      Marked.total S.graph S.q a b (fun r => ENNReal.ofReal (stay (cell S o i g) r ^ m)) ≤
        ENNReal.ofReal (C * Relative.scale ν p m i *
          ∑ x ∈ cell S o i g, response S.graph S.q a x) := by
    rw [hc hg]
    exact h.high_moment hν hp hp' hM (o := fun k => o k + 2^i*g k)
      (l := i) (hin' hg) a b hb
  have hq := h.ready.nonneg
  have hq1 := h.ready.upper
  let G := S.graph
  have hsc := scale_pos hν p m i
  have hms (g : Fin 3 → ℤ) : Measurable fun r : S.I → ℝ =>
      ENNReal.ofReal (stay (cell S o i g) r ^ m) := by
    unfold stay; fun_prop
  rw [final_law G ((measurable_cellMax S o i n).pow_const m)]
  refine Finset.sum_le_sum fun a _ => mul_le_mul' le_rfl ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : b ∈ S.panel v
  · refine mul_le_mul' le_rfl ?_
    calc ∫⁻ t, cellMax S o i n (t 0) ^ m ∂Marked.law G S.q a b
        ≤ ∫⁻ t, ∑ g ∈ tiles n, ENNReal.ofReal (stay (cell S o i g) (t 0) ^ m)
            ∂Marked.law G S.q a b := by
          refine lintegral_mono_ae ?_
          filter_upwards [Marked.law_bound G a b hq] with t ht
          refine (sup_pow_le _ (by omega)).trans (Finset.sum_le_sum fun g _ => ?_)
          have hst : 0 ≤ stay (cell S o i g) (t 0) := Finset.sum_nonneg fun y _ => by
            have h1 : t 0 y ≤ S.q y := ht.2 y
            have h2 : S.q y ≤ 1 := hq1 y
            linarith
          rw [ENNReal.ofReal_pow hst]
      _ = ∑ g ∈ tiles n, Marked.total G S.q a b
            (fun r => ENNReal.ofReal (stay (cell S o i g) r ^ m)) := by
          rw [lintegral_finsetSum (f := fun g (t : History S.I) =>
            ENNReal.ofReal (stay (cell S o i g) (t 0) ^ m)) _
            fun g _ => (hms g).comp (measurable_pi_apply 0)]
          exact Finset.sum_congr rfl fun g _ => (Marked.law_total G S.q a b (hms g)).symm
      _ ≤ ∑ g ∈ tiles n, ENNReal.ofReal (C * Relative.scale ν p m i *
            ∑ x ∈ cell S o i g, response G S.q a x) :=
          Finset.sum_le_sum fun g hg => hs g hg a b hb
      _ = ENNReal.ofReal (C * Relative.scale ν p m i *
            ∑ g ∈ tiles n, ∑ x ∈ cell S o i g, response G S.q a x) := by
          rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg fun g _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun x _ => response_nonneg ..)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (by
            have hu := cells_sum S o i n (fun x => response G S.q a x) fun x => response_nonneg ..
            rw [hin] at hu
            exact hu) (by positivity))
  · rw [hτ b hb,zero_mul,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
