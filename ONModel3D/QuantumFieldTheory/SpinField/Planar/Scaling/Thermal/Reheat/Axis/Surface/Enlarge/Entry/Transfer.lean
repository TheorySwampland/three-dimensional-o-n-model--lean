module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Uniform.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Uniform.Transfer
import Mathlib.Tactic.Linarith

/-! The joint conditional readings converge on the coupling.
One pair of labels then approximates every matrix entry on the changing rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry

open MeasureTheory Filter Recovery.Separation.Transfer
open StatisticalMechanics.PhaseDiagram
open Opening (ProjectionTransport)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer
open Equator.Contact.Outer.Redraw (flag)
open Surface.Plane.Arm.Collar.Entry (Represented projected_label)
open Equator.Contact.Outer.Entry (reading measurable_reading mem_reading mem_overlap square_overlap integral_pull)

section

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
variable {E Ω : Type*} {J JU JV : MeasurableSpace E} [e : MeasurableSpace E] [m : MeasurableSpace Ω]
    [IsFiniteMeasure ρ] {μ : @Measure E e} [IsFiniteMeasure μ] {ν : ℕ → Measure Ω}
    {π : ℕ → Ξ → Ω} {G : Ξ → E}

private theorem eventually_family {K : Type*} [Fintype K]
    (hπ : ∀ n, MeasurePreserving (π n) ρ (ν n)) (hG : MeasurePreserving G ρ μ)
    (hJ : JU ⊔ JV ≤ e) (a : Redraw.Label JU) (b : Redraw.Label JV)
    (g : K → Fin a.size × Fin b.size → ℝ) {H : K → E → ℝ} {Hn : K → ℕ → Ω → ℝ}
    (hm : ∀ k, Measurable[e] (H k)) (hi : ∀ k, Integrable (H k) μ)
    (hmn : ∀ k n, Measurable[m] (Hn k n))
    (hH : ∀ k, Square ρ (fun n => Hn k n ∘ π n) (H k ∘ G))
    {A : ℕ → Ω → Fin a.size} {B : ℕ → Ω → Fin b.size}
    (hAm : ∀ n i, MeasurableSet[m] (A n ⁻¹' {i}))
    (hBm : ∀ n j, MeasurableSet[m] (B n ⁻¹' {j}))
    (ha : ∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (a.read (G x))))
    (hb : ∀ j, Square ρ (fun n x => flag j (B n (π n x))) (fun x => flag j (b.read (G x))))
    {ε : ℝ} (he : (∑ k, ∫ x, |H k x - g k (a.read x,b.read x)| ∂μ) < ε) :
    ∀ᶠ n in atTop, (∑ k, ∫ x, |Hn k n x - g k (A n x,B n x)| ∂(ν n)) < ε := by
  let L (k : K) := ∫ x, |H k x - g k (a.read x,b.read x)| ∂μ
  let δ := (ε - ∑ k, L k) / ((Fintype.card K : ℝ) + 1)
  have hc : 0 < (Fintype.card K : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr he) hc
  let a₀ (n : ℕ) : Redraw.Label m := ⟨a.size,A n,hAm n⟩
  let b₀ (n : ℕ) : Redraw.Label m := ⟨b.size,B n,hBm n⟩
  have hlim (k : K) : Measurable (fun x => g k (a.read x,b.read x)) :=
    (a.measurable_eval b (g k)).mono hJ le_rfl
  have hnow (k : K) (n : ℕ) : Measurable (fun x => g k (A n x,B n x)) :=
    ((a₀ n).measurable_eval (b₀ n) (g k)).mono (sup_le le_rfl le_rfl) le_rfl
  have hg (k : K) : Integrable (fun x => g k (a.read x,b.read x)) μ := by
    refine Integrable.of_bound (hlim k).aestronglyMeasurable
      (∑ p, ‖g k p‖) (Eventually.of_forall fun x => ?_)
    exact Finset.single_le_sum (fun p _ => norm_nonneg (g k p)) (Finset.mem_univ _)
  have hf (k : K) : ∀ᶠ n in atTop, (∫ x, |Hn k n x - g k (A n x,B n x)| ∂(ν n)) < L k + δ := by
    have hL : (∫ x, |H k (G x) - g k (a.read (G x),b.read (G x))| ∂ρ) = L k :=
      integral_pull hG (continuous_abs.measurable.comp ((hm k).sub (hlim k)))
    have hε : (∫ x, |H k (G x) - g k (a.read (G x),b.read (G x))| ∂ρ) < L k + δ := by
      rw [hL]
      exact lt_add_of_pos_right _ hδ
    have hI : Integrable (fun x => H k (G x) - g k (a.read (G x),b.read (G x))) ρ :=
      hG.integrable_comp_of_integrable ((hi k).sub (hg k))
    filter_upwards [Redraw.eventually_label_error (hH k) ha hb (g k) hI hε] with n hn
    have heq : (∫ x, |Hn k n (π n x) - g k (A n (π n x),B n (π n x))| ∂ρ) =
        ∫ x, |Hn k n x - g k (A n x,B n x)| ∂(ν n) :=
      integral_pull (hπ n) (continuous_abs.measurable.comp ((hmn k n).sub (hnow k n)))
    rw [← heq]
    exact hn
  filter_upwards [eventually_all.mpr hf] with n hn
  refine (Finset.sum_le_sum fun k _ => (hn k).le).trans_lt ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have ht : ((Fintype.card K : ℝ) + 1) * δ = ε - ∑ k, L k := by
    dsimp only [δ]
    exact mul_div_cancel₀ _ hc.ne'
  linarith only [ht,hδ]

end

variable {Ξ E : Type*} {J JU JV K : MeasurableSpace E}
    [MeasurableSpace Ξ] [e : MeasurableSpace E]
    {ρ : Measure Ξ} {μ : @Measure E e} {β : ℕ → Length.Band} {π : ℕ → Ξ → Config} {G : Ξ → E}
    {D R DU DV : ℕ → MeasurableSpace Config}

section
variable {X Y : E → ℝ} {P Q : ℕ → Config → ℝ}

theorem transport (hd : ProjectionTransport ρ β μ π G D J)
    (hr : ProjectionTransport ρ β μ π G R K)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hP : ∀ n, MemLp (P n) 2 (XY.freeState (β n)).toMeasure) (hQ : ∀ n, MemLp (Q n) 2 (XY.freeState (β n)).toMeasure)
    (hx : Square ρ (fun n => P n ∘ π n) (X ∘ G))
    (hy : Square ρ (fun n => Q n ∘ π n) (Y ∘ G)) :
    Square ρ (fun n => reading (D n) (R n) (XY.freeState (β n)).toMeasure (P n) (Q n) ∘ π n) (reading J K μ X Y ∘ G) :=
  hr.project (mem_overlap (hX.condExp one_le_two) (hY.condExp one_le_two))
    (fun n => mem_overlap ((hP n).condExp one_le_two) ((hQ n).condExp one_le_two))
    (square_overlap (hd.project hX hP hx) (hd.project hY hQ hy))

end

variable [IsFiniteMeasure ρ] [IsFiniteMeasure μ]
    {I : Type*} [Fintype I] {X : I → E → ℝ} {P : I → ℕ → Config → ℝ}

theorem uniform_labels (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hG : MeasurePreserving G ρ μ)
    (hd : ProjectionTransport ρ β μ π G D J) (hr : ProjectionTransport ρ β μ π G R (JU ⊔ JV))
    (hX : ∀ i, MemLp (X i) 2 μ) (hP : ∀ i n, MemLp (P i n) 2 (XY.freeState (β n)).toMeasure)
    (hx : ∀ i, Square ρ (fun n => P i n ∘ π n) (X i ∘ G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Redraw.Label JU) (b : Redraw.Label JV) (g : Fin a.size × Fin b.size → I → I → ℝ),
      ∀ (A : ℕ → Config → Fin a.size) (B : ℕ → Config → Fin b.size),
        (∀ n i, MeasurableSet (A n ⁻¹' {i})) →
        (∀ n j, MeasurableSet (B n ⁻¹' {j})) →
        (∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (a.read (G x)))) →
        (∀ j, Square ρ (fun n x => flag j (B n (π n x))) (fun x => flag j (b.read (G x)))) →
        ∀ᶠ n in atTop, (∑ i, ∑ j, ∫ x,
          |reading (D n) (R n) (XY.freeState (β n)).toMeasure (P i n) (P j n) x - g (A n x,B n x) i j| ∂(XY.freeState (β n)).toMeasure) < ε := by
  let H (k : I × I) := reading J (JU ⊔ JV) μ (X k.1) (X k.2)
  let Hn (k : I × I) (n : ℕ) := reading (D n) (R n) (XY.freeState (β n)).toMeasure (P k.1 n) (P k.2 n)
  have hm (k : I × I) : Measurable[JU ⊔ JV] (H k) := measurable_reading J _ μ _ _
  have hi (k : I × I) : Integrable (H k) μ :=
    (mem_reading J _ (hX k.1) (hX k.2)).integrable one_le_two
  obtain ⟨a,b,g,hg⟩ := Redraw.label_family_of_le hr.limit hm hi hε
  refine ⟨a,b,fun p i j => g (i,j) p,?_⟩
  intro A B hAm hBm ha hb
  have hH (k : I × I) : Square ρ (fun n => Hn k n ∘ π n) (H k ∘ G) :=
    transport hd hr (hX k.1) (hX k.2) (hP k.1) (hP k.2) (hx k.1) (hx k.2)
  have hn (k : I × I) (n : ℕ) : Measurable (Hn k n) :=
    (measurable_reading (D n) (R n) (XY.freeState (β n)).toMeasure _ _).mono (hr.le n) le_rfl
  simpa only [Fintype.sum_prod_type] using
    eventually_family (ν := fun n => (XY.freeState (β n)).toMeasure) hπ hG hr.limit a b g (fun k => (hm k).mono hr.limit le_rfl)
      hi hn hH hAm hBm ha hb hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry
end
