module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Select
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mixed products recover a uniform second moment from the fixed second-moment quote. All windows in this lemma are at the actual magnetic sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Critical Reference MeasureTheory Filter Finset Network.Flow
open QFTInfra.Foundation (Point)
open Critical.Interaction (Kernel UnitTwoPoint radius)
open Network.Diagram (radius_triangle radius_distance_comm)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le info_mono)
open Letter.Packet.Field.Annulus (band within beyond pair)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second word)
open Meet.Calibration (enlarge)
open Product (Markov Spot Squares)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C L B σ ℓ t D K₁ c : ℝ} {K : Kernel 2} {G : Reference.Source}
    {A I : Type} [Fintype A] {V : Reader (A × Tag.Bits)}
    {i j : I} {S : Finset I} {ψ : RealTest} {Q : FieldLaw 2}
    {w : I → Mark.Leg} {M N : ℕ} {v : Mark.Leg}
    {H : Field 2 → ℝ} {Z : ℕ → Field 2 → ℝ}
local notation "P₀" => μ.toMeasure

def reading (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ c : ℝ)
    (w : I → Mark.Leg) (M : ℕ) (i : I) (n : ℕ) :=
  narrow μ V δ ℓ c (w i) (M+n)

def tests (ψ : RealTest) (δ : ℝ) (w : I → Mark.Leg) (M : ℕ) (i : I) (n : ℕ) :=
  ordinaryAt ψ δ (w i) (M+n)

theorem reading_capped (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ c : ℝ)
    (v : Mark.Leg) (n : ℕ) : Product.Capped μ.toMeasure (narrow μ V δ ℓ c v n) := by
  let h : Product.Capped μ.toMeasure (motif V δ v.1 (zoom n) v.2.2) :=
    ⟨motif_measurable,1,.of_forall motif_le⟩
  exact (h.conditional (info_le _)).scale _

theorem moving_bound (h : Squares μ V δ t D K₁)
    (hc : 0 < c) (hw : disjoint c w) (hM : ∀ i, ready c (w i) M) (S : Finset I) :
    ∃ b ≥ (0:ℝ), ∀ n, Second μ.toMeasure (moving (reading μ V δ ℓ c w M) S n) b := by
  let p (n : ℕ) (j : ↥S) := atSite (ready_mono (hM j.val) (Nat.le_add_right M n))
  have hw' (n : ℕ) : Product.Wide (p n) :=
    fun i j hij => hw i.val j.val (fun he => hij (Subtype.ext he))
  let L := Real.exp (D*Product.bill (p 0) + K₁*Fintype.card (↥S))
  let a := (c⁻¹)^δ / ℓ
  have hL : 0 ≤ L := (Real.exp_pos _).le
  refine ⟨|a^S.card| * Real.sqrt L,by positivity,fun n => ?_⟩
  let R := Meet.Marker.word univ (fun i => (p n i).read μ V δ t 0)
  have hR : Second μ.toMeasure R (Real.sqrt L) := by
    obtain ⟨hm,hi⟩ := h (p n) (hw' n)
    exact ⟨hm,by rw [Real.sq_sqrt hL]; exact hi⟩
  have he : moving (reading μ V δ ℓ c w M) S n = (a ^ S.card) • R := by
    funext ω
    unfold R moving Meet.Marker.word reading
    rw [← prod_attach S,univ_eq_attach]
    change (∏ j ∈ S.attach, narrow μ V δ ℓ c (w j.val) (M+n) ω) = _
    simp only [Pi.smul_apply,smul_eq_mul]
    calc
      _ = ∏ j ∈ S.attach, a * (p n j).read μ V δ t 0 ω :=
        prod_congr rfl fun j _ => congrFun (narrow_eq μ V δ ℓ t hc
          (ready_mono (hM j.val) (Nat.le_add_right M n))) ω
      _ = _ := by rw [prod_mul_distrib,prod_const,card_attach]
  rw [he]
  exact Meet.Calibration.multiply _ hR (Real.sqrt_nonneg _)

theorem second_right {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {U Z : Ω → ℝ} (h : Second ν U B) (hZ : Measurable Z) (hb : ∀ ω, |Z ω| ≤ 1) :
    Second ν (U*Z) B := by
  have he (ω : Ω) : |(U*Z) ω| ≤ |U ω| := by
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb ω)
  have hv : MemLp (U*Z) 2 ν := h.1.mono (h.1.aestronglyMeasurable.mul hZ.aestronglyMeasurable)
    (.of_forall fun ω => by simpa only [Real.norm_eq_abs] using he ω)
  refine ⟨hv,(integral_mono hv.integrable_sq h.1.integrable_sq ?_).trans h.2⟩
  exact fun ω => sq_le_sq.mpr (he ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
