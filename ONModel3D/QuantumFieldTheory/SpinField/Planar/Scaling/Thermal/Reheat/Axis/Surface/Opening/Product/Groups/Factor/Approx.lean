module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Represented
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Weighted.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Weighted.Mean
import Mathlib.Tactic.Linarith

/-! Two finite magnetic labels can jointly approximate bounded readings of a joined record.
Transport gives the same approximation on the actual observations of each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product

open StatisticalMechanics.PhaseDiagram Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Plane.Bridge (Config)
open Filter MeasureTheory Set Recovery.Separation.Transfer
open Recovery.Relay.Label (clip clip_nonneg clip_le_one)
open Equator.Contact.Outer.Redraw (Label flag label_family_of_le label_vanishes)
open scoped Topology

/-- A finite family of unit readings of a joined magnetic record has a common pair
of finite labels, whose transported readouts approximate the same family in mean square. -/
theorem factor_unit {Ξ E K : Type*} {JU JV : MeasurableSpace E} [Fintype K] [Nonempty E]
    [MeasurableSpace Ξ] [e : MeasurableSpace E]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {μ : Measure E} [IsProbabilityMeasure μ]
    {β : ℕ → Length.Band} {π : ℕ → Ξ → Config} {G : Ξ → E}
    (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hG : MeasurePreserving G ρ μ)
    {DU DV : ℕ → MeasurableSpace Config}
    (hU : ProjectionTransport ρ β μ π G DU JU) (hV : ProjectionTransport ρ β μ π G DV JV)
    (hrepU : Surface.Plane.Arm.Collar.Entry.Represented ρ β μ π G JU) (hrepV : Surface.Plane.Arm.Collar.Entry.Represented ρ β μ π G JV)
    {u : K → E → ℝ} {P : K → ℕ → Config → ℝ}
    (hu : ∀ k, Measurable[JU ⊔ JV] (u k)) (hub : ∀ k x, 0 ≤ u k x ∧ u k x ≤ 1)
    (hP : ∀ k, Square ρ (fun n => P k n ∘ π n) (u k ∘ G))
    (hPb : ∀ k n σ, 0 ≤ P k n σ ∧ P k n σ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : Label JU) (R : Label JV) (c : K → Fin L.size × Fin R.size → ℝ)
      (A : ℕ → Config → Fin L.size) (B : ℕ → Config → Fin R.size),
      (∀ n i, MeasurableSet[DU n] (A n ⁻¹' {i})) ∧
      (∀ n i, MeasurableSet[DV n] (B n ⁻¹' {i})) ∧
      (∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (L.read (G x)))) ∧
      (∀ i, Square ρ (fun n x => flag i (B n (π n x))) (fun x => flag i (R.read (G x)))) ∧
      (∀ k y, 0 ≤ c k y ∧ c k y ≤ 1) ∧
      (∀ k, (∫ x, (u k x - c k (L.read x,R.read x))^2 ∂μ) ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ k, (∫ x, (P k n (π n x) - c k (A n (π n x),B n (π n x)))^2 ∂ρ) ≤ ε := by
  classical
  let _ : MeasurableSpace E := e
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hJ := sup_le hU.limit hV.limit
  have hum (k : K) : Measurable (u k) := (hu k).mono hJ le_rfl
  have hui (k : K) : MemLp (u k) 2 μ := mem_unit (hum k) (hub k)
  obtain ⟨L,R,q,hq⟩ := label_family_of_le (μ := μ) hJ hu
    (fun k => (hui k).integrable one_le_two) hη
  obtain ⟨A,hA,hSA⟩ := Surface.Plane.Arm.Collar.Entry.projected_label hπ hU hrepU L (L.read (Classical.choice ‹Nonempty E›))
  obtain ⟨B,hB,hSB⟩ := Surface.Plane.Arm.Collar.Entry.projected_label hπ hV hrepV R (R.read (Classical.choice ‹Nonempty E›))
  let c (k : K) (y : Fin L.size × Fin R.size) := clip (q k y)
  have hc (k : K) (y : Fin L.size × Fin R.size) : 0 ≤ c k y ∧ c k y ≤ 1 :=
    ⟨clip_nonneg _,clip_le_one _⟩
  let M (k : K) (x : E) := c k (L.read x,R.read x)
  let N (k : K) (n : ℕ) (σ : Config) := c k (A n σ,B n σ)
  have hMm (k : K) : Measurable (M k) := (L.measurable_eval R (c k)).mono hJ le_rfl
  have hMi (k : K) : MemLp (M k) 2 μ := mem_unit (hMm k) fun _ => hc k _
  have hNm (k : K) (n : ℕ) : Measurable (N k n) := by
    have h₁ : Measurable (A n) := measurable_to_countable' fun i => (hU.le n) _ (hA n i)
    have h₂ : Measurable (B n) := measurable_to_countable' fun i => (hV.le n) _ (hB n i)
    exact (measurable_of_countable (c k)).comp (h₁.prodMk h₂)
  have hNi (k : K) (n : ℕ) : MemLp (N k n ∘ π n) 2 ρ :=
    mem_unit ((hNm k n).comp (hπ n).measurable) fun _ => hc k _
  have hstat (k : K) : (∫ x, |u k x - M k x| ∂μ) < η := by
    let Q (x : E) := q k (L.read x,R.read x)
    have hQm : Measurable Q := (L.measurable_eval R (q k)).mono hJ le_rfl
    have hQi : Integrable Q μ := Integrable.of_bound hQm.aestronglyMeasurable (∑ y, ‖q k y‖)
      (.of_forall fun x => Finset.single_le_sum (fun y _ => norm_nonneg (q k y)) (Finset.mem_univ _))
    have hs : (∫ x, |u k x - Q x| ∂μ) ≤ ∑ j, ∫ x, |u j x - q j (L.read x,R.read x)| ∂μ :=
      Finset.single_le_sum (f := fun j => ∫ x, |u j x - q j (L.read x,R.read x)| ∂μ)
        (fun j _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ k)
    exact (integral_mono (((hui k).integrable one_le_two).sub ((hMi k).integrable one_le_two)).abs
      (((hui k).integrable one_le_two).sub hQi).abs fun x => abs_sub_clip_le (hub k x) _).trans_lt
        (hs.trans_lt hq)
  have hunit_sq {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : (a-b)^2 ≤ |a-b| := by
    have hab : |a-b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
    nlinarith only [sq_abs (a-b),mul_le_of_le_one_right (abs_nonneg (a-b)) hab]
  refine ⟨L,R,c,A,B,hA,hB,hSA,hSB,hc,fun k => ?_,eventually_all.mpr fun k => ?_⟩
  · have hdiff := (hui k).sub (hMi k)
    exact (integral_mono hdiff.integrable_sq (hdiff.integrable one_le_two).abs
      fun x => hunit_sq (hub k x) (hc k _)).trans (le_of_lt ((hstat k).trans (by dsimp [η]; linarith)))
  · have hstat' : (∫ x, |u k (G x) - M k (G x)| ∂ρ) < η := by
      rw [← (integral_map_of_stronglyMeasurable hG.measurable
        (f := fun x => |u k x - M k x|) ((hum k).sub (hMm k)).abs.stronglyMeasurable),hG.map_eq]
      exact hstat k
    have hU₁ := (hui k).comp_measurePreserving hG
    have hM₁ := (hMi k).comp_measurePreserving hG
    have hN := label_vanishes hSA hSB (c k)
    filter_upwards [(hP k).vanishes.2.eventually_lt_const hη,hN.2.eventually_lt_const hη] with n hn hp
    have hP₁ := (hP k).varying n
    have hN₁ := hNi k n
    have he₁ := mean_abs_triangle (hP₁.integrable one_le_two) (hU₁.integrable one_le_two)
      (hN₁.integrable one_le_two)
    have he₂ := mean_abs_triangle (hU₁.integrable one_le_two) (hM₁.integrable one_le_two)
      (hN₁.integrable one_le_two)
    simp only [Function.comp_apply] at he₁ he₂
    have hp' : (∫ x, |M k (G x) - N k n (π n x)| ∂ρ) < η := by
      simp only [M,N,abs_sub_comm]
      exact hp
    have hs : (∫ x, (P k n (π n x) - N k n (π n x))^2 ∂ρ) ≤
        ∫ x, |P k n (π n x) - N k n (π n x)| ∂ρ :=
      integral_mono (hP₁.sub hN₁).integrable_sq ((hP₁.sub hN₁).integrable one_le_two).abs
        (fun x => hunit_sq (hPb k n _) (hc k _))
    change (∫ x, (P k n (π n x) - N k n (π n x))^2 ∂ρ) ≤ ε
    change (∫ x, |P k n (π n x) - u k (G x)| ∂ρ) < η at hn
    dsimp [η] at hn hp' hstat'
    linarith only [he₁,he₂,hs,hn,hp',hstat',hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product
end
