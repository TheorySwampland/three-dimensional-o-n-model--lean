module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Control
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Assemble the objects of the selection theorem from an analytic response
with one loss of width and from the equation of the period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter MeasureTheory Chart Set
open Residue (ReferenceData)
open Residue.ReferenceData (Compatible)
open Selection.Path (Operator)
open scoped Topology

variable {Ω G D F X κ : Type*} [MeasurableSpace Ω] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype κ] {cost : Ω → ℝ} {nonneg : ∀ ω, 0 ≤ cost ω} {measurable : Measurable cost}

/-- The response of the table to the marginal directions, for all pairs of
widths in one interval. It loses the difference of the widths once. -/
structure Response (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (cost : Ω → ℝ) (nonneg : ∀ ω, 0 ≤ cost ω) (measurable : Measurable cost)
    (o : ℝ → Table.Map Ω) (a b ρ K : ℝ) where
  map : ℝ → ℝ → Table.Map Ω → G →L[ℝ] Table.Map Ω
  radius : 0 < ρ
  reference : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Table.relax cost nonneg measurable u v (o u) = o v
  bound : ∀ u v, a ≤ u → u < v → v ≤ b →
    Majorant (map u v) (o u) ρ (K/(v-u)) ∧ ‖map u v (o u)‖ ≤ K/(v-u)
  restrict : ∀ u u' v v', a ≤ u → u ≤ u' → u' < v' → u < v → v ≤ v' → v' ≤ b →
    ∀ x ∈ Metric.ball (o u) ρ, (Table.relax cost nonneg measurable v v').comp (map u v x) =
      map u' v' (Table.relax cost nonneg measurable u u' x)

/-- Read finitely many entries, each with its own factor. -/
def entries (r : κ → ℝ) (w : κ → Ω) : Table.Map Ω →L[ℝ] κ → ℝ :=
  ContinuousLinearMap.pi fun j => r j • Table.eval (w j)

omit [Fintype κ] in
theorem entries_apply (r : κ → ℝ) (w : κ → Ω) (x : Table.Map Ω) (j : κ) :
    entries r w x j = r j * x (w j) := rfl

omit [Fintype κ] in
theorem entries_relax (w : κ → Ω) {u v : ℝ} (h : u ≤ v) :
    (entries (fun j => Real.exp ((v-u) * cost (w j))) w).comp
      (Table.relax cost nonneg measurable u v) = entries (fun _ => 1) w := by
  ext x j
  change Real.exp ((v-u) * cost (w j)) * Table.relax cost nonneg measurable u v x (w j) = 1 * x (w j)
  rw [Table.relax_apply_of_le _ _ _ h,← mul_assoc,← Real.exp_add]
  congr 1
  rw [show (v-u) * cost (w j) + -(v-u) * cost (w j) = 0 by ring,Real.exp_zero]

variable {o : ℝ → Table.Map Ω} {a b ρ K β β' δ : ℝ}

/-- The spaces and restrictions of the selection theorem. The three maps
which the calibration replaces are zero. -/
def spaces (cost : Ω → ℝ) (nonneg : ∀ ω, 0 ≤ cost ω) (measurable : Measurable cost)
    (hδ : 0 ≤ δ) (w : κ → Ω) (Z : X → Table.Map Ω) :
    ReferenceData X (κ → ℝ) (Table.Map Ω) (Table.Map Ω) (fun _ => Table.Map Ω) where
  Z := Z
  f := 0
  W := 0
  D := 0
  L := Table.relax cost nonneg measurable β β'
  P := entries (fun _ => 1) w
  R η := Table.relax cost nonneg measurable β' (β'+η*δ)
  contract := Table.contract cost nonneg measurable β β'
  rows η hη := ⟨Table.contract cost nonneg measurable _ _,
    entries (fun j => Real.exp ((β'+η*δ-β') * cost (w j))) w,
    entries_relax w (le_add_of_nonneg_right (mul_nonneg hη.1.le hδ))⟩

variable [CompleteSpace G]

/-- The analytic response and the equation of the period give all objects
which the selection theorem asks from the magnetic table. The operator
bounds hold with one loss of width. -/
theorem Response.package_last (R : Response G cost nonneg measurable o a b ρ K) (hβ : a ≤ β)
    (hβ' : β < β') (hδ : 0 < δ) (hb : β'+2*δ ≤ b) (hK : 0 ≤ K)
    {w : κ → Ω} {J : G ≃L[ℝ] κ → ℝ}
    (hJ : (entries (fun _ => 1) w).comp (R.map β β' (o β)) = J.toContinuousLinearMap)
    (e : Chart.Equation (o (β'+δ)) G D F) {Z : X → Table.Map Ω} (hZ : Z 0 = o β) :
    ∃ (e' : Chart.Equation (Z 0) G D F)
      (I : Path.Move.Insertion (Measure.count : Measure ℕ) (Z 0)
        (Table.relax cost nonneg measurable β β') e'.period (R.map β β') 0)
      (op : Operator (κ → ℝ) (fun _ => Table.Map Ω)),
      e'.map = e.map ∧ e'.base = e.base ∧ e'.last = e.last ∧
      (∀ x, e'.rhs x = e.rhs (Table.relax cost nonneg measurable β (β'+δ) x)) ∧
      (∀ᶠ x in 𝓝 (Z 0), I.full x = R.map β β' x) ∧
      AnalyticAt ℝ (R.map β β') (Z 0) ∧ (∃ C, op.Bounds C) ∧
      ∀ᶠ x in 𝓝 (Z 0), Compatible (Layer.calibrated
        (spaces (β := β) (β' := β') cost nonneg measurable hδ.le w Z) J (R.map β β') e'.period)
          op x := by
  classical
  let S := spaces (β := β) (β' := β') cost nonneg measurable hδ.le w Z
  let A := R.map β β'
  let Q := entries (fun j => Real.exp ((β'+2*δ-β') * cost (w j))) w
  let Q' := ContinuousLinearMap.compL ℝ G (Table.Map Ω) (κ → ℝ) Q
  have hββ : β ≤ β' := hβ'.le
  have hball : Metric.ball (Z 0) ρ ∈ 𝓝 (Z 0) := Metric.ball_mem_nhds _ R.radius
  have hlast (z : Table.Map Ω) {s : ℝ} (hs : 0 ≤ s) : S.R s (S.L z) =
      Table.relax cost nonneg measurable β (β'+s*δ) z :=
    congrArg (fun T : Table.Map Ω →L[ℝ] Table.Map Ω => T z)
      (Table.relax_comp cost nonneg measurable hββ (le_add_of_nonneg_right (mul_nonneg hs hδ.le)))
  have hcenter {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) : Chart.center S s = o (β'+s*δ) := by
    have h₀ := mul_nonneg hs.1.le hδ.le
    have h₁ := mul_le_mul_of_nonneg_right hs.2 hδ.le
    change S.R s (S.L (Z 0)) = _
    rw [hlast _ hs.1.le,hZ]
    exact R.reference _ _ hβ (by linarith only [hββ,h₀]) (by linarith only [h₁,hb,hδ])
  have hresp (z : Table.Map Ω) (hz : z ∈ Metric.ball (Z 0) ρ) {r s : ℝ} (hs : 0 < s) (hr : s < r)
      (hr' : r ≤ 2) : (Table.relax cost nonneg measurable β' (β'+r*δ)).comp (A z) =
        R.map (β'+s*δ) (β'+r*δ) (S.R s (S.L z)) := by
    have h₀ := mul_pos hs hδ
    have h₁ := mul_lt_mul_of_pos_right hr hδ
    have h₂ := mul_le_mul_of_nonneg_right hr' hδ.le
    rw [hlast z hs.le]
    exact R.restrict _ _ _ _ hβ (by linarith only [hββ,h₀]) (by linarith only [h₁]) hβ'
      (by linarith only [h₀,h₁]) (by linarith only [h₂,hb]) z (hZ ▸ hz)
  have hread (z : Table.Map Ω) (hz : z ∈ Metric.ball (Z 0) ρ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
      S.P.comp (A z) = Q' (R.map (β'+s*δ) (β'+2*δ) (S.R s (S.L z))) := by
    rw [← hresp z hz hs.1 (by linarith only [hs.2]) le_rfl]
    change (entries (fun _ => 1) w).comp (A z) = Q.comp _
    rw [← ContinuousLinearMap.comp_assoc,entries_relax w (by linarith only [hδ])]
  have hL : Table.relax cost nonneg measurable β (β'+δ) (Z 0) = o (β'+δ) := by
    rw [hZ]
    exact R.reference _ _ hβ (by linarith only [hββ,hδ]) (by linarith only [hδ,hb])
  let e' := pull e (Table.relax cost nonneg measurable β (β'+δ)) hL
  have hper : ∀ᶠ z in 𝓝 (Z 0), e'.period z = e.period (S.R 1 (S.L z)) := by
    filter_upwards [pull_period e _ hL] with z hz
    rw [hlast z zero_le_one,one_mul]
    exact hz
  obtain ⟨ρ',hρ',C,hC⟩ := exists_majorant e.period_analytic
  let r₀ := min ρ ρ'
  have hr₀ : 0 < r₀ := lt_min R.radius hρ'
  let K' := max (K/δ) (max (‖Q'‖ * (K/δ)) (max ‖J.toContinuousLinearMap‖
    (max C ‖e.period (o (β'+δ))‖)))
  have hKδ : 0 ≤ K/δ := div_nonneg hK hδ.le
  have hY : ∀ r ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioo 0 r,
      Majorant (R.map (β'+s*δ) (β'+r*δ)) (Chart.center S s) r₀ (K'/(r-s)) ∧
        ‖R.map (β'+s*δ) (β'+r*δ) (Chart.center S s)‖ ≤ K'/(r-s) := by
    intro r hr s hs
    have h₀ := mul_pos hs.1 hδ
    have h₁ := mul_lt_mul_of_pos_right hs.2 hδ
    have h₂ := mul_le_mul_of_nonneg_right hr.2 hδ.le
    have h := R.bound (β'+s*δ) (β'+r*δ) (by linarith only [hβ,hββ,h₀]) (by linarith only [h₁])
      (by linarith only [h₂,hb,hδ])
    have hk : K/(β'+r*δ-(β'+s*δ)) ≤ K'/(r-s) := by
      rw [show β'+r*δ-(β'+s*δ) = δ*(r-s) by ring,← div_div]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hs.2.le)
    rw [hcenter ⟨hs.1,hs.2.le.trans hr.2⟩]
    exact ⟨majorant_mono (majorant_shrink h.1 hr₀ (min_le_left _ _)) hk,h.2.trans hk⟩
  have hP : ∀ s ∈ Ioc (0:ℝ) 1,
      Majorant (fun y => Q' (R.map (β'+s*δ) (β'+2*δ) y)) (Chart.center S s) r₀ K' ∧
        Q' (R.map (β'+s*δ) (β'+2*δ) (Chart.center S s)) = J.toContinuousLinearMap := by
    intro s hs
    have h₀ := mul_pos hs.1 hδ
    have h₁ := mul_le_mul_of_nonneg_right hs.2 hδ.le
    constructor
    · have h := R.bound (β'+s*δ) (β'+2*δ) (by linarith only [hβ,hββ,h₀])
        (by linarith only [h₁,hδ]) hb
      have hk : K/(β'+2*δ-(β'+s*δ)) ≤ K/δ :=
        div_le_div_of_nonneg_left hK hδ (by linarith only [h₁])
      rw [hcenter hs]
      refine majorant_mono (majorant_map (majorant_mono
        (majorant_shrink h.1 hr₀ (min_le_left _ _)) hk) hr₀ Q') ?_
      exact (le_max_left _ _).trans (le_max_right _ _)
    · have h := hread (Z 0) (Metric.mem_ball_self R.radius) hs
      change S.P.comp (A (Z 0)) = Q' (R.map _ _ (Chart.center S s)) at h
      rw [← h,← hJ,← hZ]
      rfl
  have hN : Chart.center S 1 = o (β'+δ) := by
    rw [hcenter ⟨zero_lt_one,le_rfl⟩,one_mul]
  obtain ⟨op,hop,hcomp⟩ := Chart.controlled (S := S) (A := A) (M := e'.period) (J := J)
    (Y := fun r s => R.map (β'+s*δ) (β'+r*δ))
    (P := fun s y => Q' (R.map (β'+s*δ) (β'+2*δ) y)) (N := e.period) (K := K') hr₀
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hY hP
    (by
      rw [hN]
      refine majorant_mono (majorant_shrink hC hr₀ (min_le_right _ _)) ?_
      exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _))
    (by
      rw [hN]
      exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _))
    (by
      filter_upwards [hball,hper] with z hz hz'
      refine ⟨fun r hr s hs => ?_,fun s hs => hread z hz hs,hz'⟩
      exact hresp z hz hs.1 hs.2 (hr.2.trans one_le_two))
  let v₀ := (β+β')/2
  have hv₀ : β < v₀ ∧ v₀ < β' := ⟨by unfold v₀; linarith only [hβ'],by unfold v₀; linarith only [hβ']⟩
  have hroom : ∀ᶠ x in 𝓝 (Z 0), A x =
      (Table.relax cost nonneg measurable v₀ β').comp (R.map β v₀ x) := by
    filter_upwards [hball] with x hx
    have h := R.restrict β β v₀ β' hβ le_rfl hβ' hv₀.1 hv₀.2.le (by linarith only [hb,hδ]) x (hZ ▸ hx)
    rw [h,Table.relax_self]
    rfl
  let I := insertion (nonneg := nonneg) (measurable := measurable) hv₀.2 hββ e'.period A
    (R.map β v₀) hroom
  refine ⟨e',I,op,rfl,rfl,rfl,fun _ => rfl,?_,?_,hop,hcomp⟩
  · filter_upwards [I.balance] with x hx
    have he : (fun i : ℕ => (Table.relax cost nonneg measurable β β').comp
        (Chart.Phase.folded (I.row x i) (e'.period x) (I.periods x i))) =
          fun i => (Table.relax cost nonneg measurable β β').comp (I.row x i) :=
      funext fun i => congrArg _ (folded_zero _ _)
    change (∫ i, (Table.relax cost nonneg measurable β β').comp
      (Chart.Phase.folded (I.row x i) (e'.period x) (I.periods x i)) ∂Measure.count) = _
    rw [he]
    exact hx.2.2.1
  · obtain ⟨p,hp,_⟩ := (R.bound β β' hβ hβ' (by linarith only [hb,hδ])).1
    rw [hZ]
    exact ⟨p,_,hp⟩

/-- Selection data without naming the projection to the period matrix. -/
theorem Response.package (R : Response G cost nonneg measurable o a b ρ K) (hβ : a ≤ β)
    (hβ' : β < β') (hδ : 0 < δ) (hb : β'+2*δ ≤ b) (hK : 0 ≤ K)
    {w : κ → Ω} {J : G ≃L[ℝ] κ → ℝ}
    (hJ : (entries (fun _ => 1) w).comp (R.map β β' (o β)) = J.toContinuousLinearMap)
    (e : Chart.Equation (o (β'+δ)) G D F) {Z : X → Table.Map Ω} (hZ : Z 0 = o β) :
    ∃ (e' : Chart.Equation (Z 0) G D F)
      (I : Path.Move.Insertion (Measure.count : Measure ℕ) (Z 0)
        (Table.relax cost nonneg measurable β β') e'.period (R.map β β') 0)
      (op : Operator (κ → ℝ) (fun _ => Table.Map Ω)),
      e'.map = e.map ∧ e'.base = e.base ∧
      (∀ x, e'.rhs x = e.rhs (Table.relax cost nonneg measurable β (β'+δ) x)) ∧
      (∀ᶠ x in 𝓝 (Z 0), I.full x = R.map β β' x) ∧
      AnalyticAt ℝ (R.map β β') (Z 0) ∧ (∃ C, op.Bounds C) ∧
      ∀ᶠ x in 𝓝 (Z 0), Compatible (Layer.calibrated
        (spaces (β := β) (β' := β') cost nonneg measurable hδ.le w Z) J (R.map β β') e'.period)
          op x := by
  obtain ⟨e',I,op,h₁,h₂,_,h₃⟩ := R.package_last hβ hβ' hδ hb hK hJ e hZ
  exact ⟨e',I,op,h₁,h₂,h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
