module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Decouple
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Pair
import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Relative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The true-spin information is a relative entropy at each temperature.
Bounded tests detect it at a fixed separation, with one alphabet size
for every row of the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open MeasureTheory Filter StatisticalMechanics PhaseDiagram InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Recovery.Layer (pair pair_fst pair_snd combine combine_read continuous_combine)
open Recovery.Cell (information_le)
open Equator.Arm.Opening.Guard (Weak read_measurable information_depends)
open scoped ENNReal

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B : Finset Site}

private abbrev f (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site) :=
  windowDensity 2 A (β,ν)

private theorem density (hν : Detect.Row β ν) (h : Disjoint A B) :
    pair ν A B = ((reference 2 A).prod (reference 2 B)).withDensity
      (fun z => ENNReal.ofReal (f β ν (A ∪ B) (combine h z))) := by
  have hm : MeasurePreserving (combine h) ((reference 2 A).prod (reference 2 B))
      (reference 2 (A ∪ B)) := measurePreserving_piFinsetUnion h (fun _ => sphereLaw 2)
  have hh : pair ν A B = (ν.toMeasure.map (read (A ∪ B))).map (combine h).symm := by
    rw [Measure.map_map (combine h).symm.measurable (continuous_read _).measurable]
    refine congrArg (fun g => ν.toMeasure.map g) (funext fun σ => ?_)
    simp only [Function.comp_apply, ← combine_read h, MeasurableEquiv.symm_apply_apply]
  have hd : ν.toMeasure.map (read (A ∪ B)) =
      (reference 2 (A ∪ B)).withDensity (fun z => ENNReal.ofReal (f β ν (A ∪ B) z)) :=
    marginal_eq_withDensity (resamplesWindow_of_gibbs hν.gibbs _)
  rw [hh, hd]
  ext s hs
  rw [Measure.map_apply (combine h).symm.measurable hs,
    withDensity_apply _ ((combine h).symm.measurable hs), withDensity_apply _ hs,
    ← hm.map_eq, setLIntegral_map ((combine h).symm.measurable hs)
      (f β ν (A ∪ B)).continuous.measurable.ennreal_ofReal hm.measurable]
  simp only [← Set.preimage_comp, MeasurableEquiv.symm_comp_self, Set.preimage_id]

private def ratio (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (h : Disjoint A B)
    (p : Pattern 2 A × Pattern 2 B) :=
  f β ν (A ∪ B) (combine h p) / (f β ν A p.1 * f β ν B p.2)

private theorem continuous_ratio (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (h : Disjoint A B) : Continuous (ratio β ν h) :=
  ((f β ν (A ∪ B)).continuous.comp (continuous_combine h)).div
    (((f β ν A).continuous.comp continuous_fst).mul ((f β ν B).continuous.comp continuous_snd))
    (fun _ => (mul_pos (windowDensity_pos _ _ _) (windowDensity_pos _ _ _)).ne')

private theorem likelihood (hν : Detect.Row β ν) (h : Disjoint A B) :
    pair ν A B = ((pair ν A B).fst.prod (pair ν A B).snd).withDensity
      (fun z => ENNReal.ofReal (ratio β ν h z)) := by
  have hd (U : Finset Site) : ν.toMeasure.map (read U) =
      (reference 2 U).withDensity (fun z => ENNReal.ofReal (f β ν U z)) :=
    marginal_eq_withDensity (resamplesWindow_of_gibbs hν.gibbs U)
  have hm (U : Finset Site) := (f β ν U).continuous.measurable.ennreal_ofReal
  have hm' : Measurable (fun z : Pattern 2 A × Pattern 2 B =>
      ENNReal.ofReal (f β ν A z.1) * ENNReal.ofReal (f β ν B z.2)) :=
    ((hm A).comp measurable_fst).mul ((hm B).comp measurable_snd)
  rw [pair_fst, pair_snd, hd, hd, prod_withDensity (hm A) (hm B),
    ← withDensity_mul _ hm'
      (continuous_ratio β ν h).measurable.ennreal_ofReal, density hν h]
  congr 1
  funext p
  have ha : 0 < f β ν A p.1 := windowDensity_pos _ _ _
  have hb : 0 < f β ν B p.2 := windowDensity_pos _ _ _
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (mul_pos ha hb).le,
    ratio, mul_div_cancel₀ _ (mul_pos ha hb).ne']

theorem pair_info (hν : Detect.Row β ν) (h : Disjoint A B) :
    let P := pair ν A B
    klDiv P (P.fst.prod P.snd) ≠ ⊤ ∧
      (klDiv P (P.fst.prod P.snd)).toReal = Detect.Displacement.Report.Layer.cmi β ν ∅ B A := by
  have hm := (continuous_read (N := 2) A).measurable.prodMk (continuous_read B).measurable
  have : IsProbabilityMeasure (pair ν A B) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hp : ∀ p, 0 < ratio β ν h p := fun _ =>
    div_pos (windowDensity_pos _ _ _) (mul_pos (windowDensity_pos _ _ _) (windowDensity_pos _ _ _))
  have hc := continuous_ratio β ν h
  have he : (∫ p, Real.log (ratio β ν h p) ∂pair ν A B) = Detect.Displacement.Report.Layer.cmi β ν ∅ A B := by
    rw [pair, integral_map hm.aemeasurable (hc.log fun p => (hp p).ne').aestronglyMeasurable,
      ← Detect.Window.Ramp.Budget.integral_info]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [ratio, combine_read, f, Detect.Window.Ramp.Budget.info, Detect.Window.Ramp.Budget.actual,
      Real.log_div (windowDensity_pos _ _ _).ne'
        (mul_pos (windowDensity_pos _ _ _) (windowDensity_pos _ _ _)).ne',
      Real.log_mul (windowDensity_pos _ _ _).ne' (windowDensity_pos _ _ _).ne']
    ring
  have hn : 0 ≤ Detect.Displacement.Report.Layer.cmi β ν ∅ A B := by
    rw [hν.state]
    exact Guard.cmi_nonneg ⟨β,hν.band⟩ h
  dsimp only
  rw [LayerBridge.Exterior.klDiv_eq_log hc hp (likelihood hν h), he,
    ENNReal.toReal_ofReal hn]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  simp only [Detect.Displacement.Report.Layer.cmi, Finset.empty_union, Finset.union_comm A B, add_comm]

theorem decouples_at (hν : Detect.Row β ν) {P Q : Finset Site} (hd : Disjoint P Q)
    {K : SpinConfiguration 2 × SpinConfiguration 2 → ℝ} {C η δ r : ℝ} {N : ℕ}
    (h : Recovery.Block.Compact.Joint ν.toMeasure (Recovery.Cell.information (Q : Set Site))
      (Recovery.Cell.information (P : Set Site)) K)
    (hm : Recovery.Block.Compact.Moment ν.toMeasure K C)
    (ha : Recovery.Block.Compact.Approx ν.toMeasure (Recovery.Cell.information (P : Set Site)) K N η)
    (hr : 1 ≤ r) (hw : Weak ν P Q δ) :
    Detect.Displacement.Report.Layer.cmi β ν ∅ P Q ≤
      r^4 * (2*η + N*(2*δ)) + 4/r * C := by
  have hi := (pair_info hν hd.symm).2
  rw [Recovery.Layer.pair_fst,Recovery.Layer.pair_snd] at hi
  rw [← hi]
  refine (Equator.Arm.Opening.Guard.Decouple.information_bound h (information_le _) (information_le _)
    (read_measurable Q) (read_measurable P) hm hr).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
  refine Equator.Arm.Opening.Guard.Decouple.total h (information_le _) (information_le _) ha fun φ ψ hφ hψ hφ' hψ' => ?_
  have ht := hw ψ φ (hψ.mono (information_le _) le_rfl) (hφ.mono (information_le _) le_rfl)
    (information_depends hψ) (information_depends hφ) hψ' hφ'
  rwa [mul_comm (∫ σ, ψ σ ∂ν.toMeasure),integral_congr_ae
    (.of_forall fun σ => mul_comm (ψ σ) (φ σ))] at ht

theorem decouples (κ s ε : ℝ) (hs : 0 < s) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ r : ℝ in atTop, ∀ (β : Length.Band) (P Q : Finset Site),
      (∀ x ∈ P, ‖x‖ ≤ κ*r) → (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) →
      Weak (XY.freeState β) P Q δ → information β ∅ P Q ≤ ε := by
  let M : ℕ := ⌈24 * |κ|/s⌉₊
  have hM : 24 * |κ| ≤ M*s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  obtain ⟨C,hC,hu⟩ := Opening.Block.Compact.uniform_all M
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let R := 1 + 8*C/ε
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hRC : 4/R*C ≤ ε/2 := by
    have he : ε*R = ε + 8*C := by
      unfold R
      field_simp
    rw [div_mul_eq_mul_div,div_le_iff₀ hR₀]
    linarith only [he,hε]
  let η := ε/(8*R^4)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN⟩ := hu η hη
  let δ := ε/(8*R^4*(N+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : R^4*(2*η) = ε/4 := by
    unfold η
    field_simp
    ring
  have h₂ : R^4*(((N:ℝ)+1)*(2*δ)) = ε/4 := by
    unfold δ
    field_simp
    ring
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop (24/s)] with r hr
  intro β P Q hP hQ hw
  have hr' : 24 ≤ s*r := by
    rw [mul_comm]
    exact (div_le_iff₀ hs).mp hr
  have hr₀ : 0 < r := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hr') hs.le
  let n := ⌊s*r/12⌋₊
  have hn₁ : (n:ℝ) ≤ s*r/12 := Nat.floor_le (by positivity)
  have hn₂ : s*r/12 < n+1 := Nat.lt_floor_add_one _
  have hn : 1 ≤ n := Nat.le_floor (by push_cast; linarith only [hr'])
  have hbox : (P : Set Site) ⊆ (box (M*n) : Set Site) := by
    intro x hx
    refine Critical.mem_box_norm.mpr ((hP x hx).trans ?_)
    push_cast
    have ha : κ*r ≤ |κ| * r := mul_le_mul_of_nonneg_right (le_abs_self κ) hr₀.le
    have hb : 24 * |κ| * r ≤ M*s*r := mul_le_mul_of_nonneg_right hM hr₀.le
    have hc : (M:ℝ)*(s*r/24) ≤ M*n :=
      mul_le_mul_of_nonneg_left (by linarith only [hn₂,hr']) (Nat.cast_nonneg M)
    linarith only [ha,hb,hc]
  have hdist : ∀ x ∈ (Q : Set Site), ∀ y ∈ (P : Set Site), 12*(n:ℝ) ≤ ‖x-y‖ := by
    intro x hx y hy
    rw [norm_sub_rev]
    linarith only [hQ y hy x hx,hn₁]
  have hdis : Disjoint P Q := Finset.disjoint_left.mpr fun x hx hx' => by
    have h := hQ x hx x hx'
    rw [sub_self,norm_zero] at h
    linarith only [h,hr']
  obtain ⟨⟨K,hK⟩,hall⟩ := hN β n hn (Q : Set Site) (P : Set Site) (.inr hbox) hdist
  obtain ⟨hm,ha⟩ := hall K hK
  refine (decouples_at (Detect.Row.of_band β) hdis hK hm ha hR hw).trans ?_
  have hl : R^4*((N:ℝ)*(2*δ)) ≤ R^4*(((N:ℝ)+1)*(2*δ)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    linarith only
  linarith only [h₁,h₂,hl,hRC,hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
end
