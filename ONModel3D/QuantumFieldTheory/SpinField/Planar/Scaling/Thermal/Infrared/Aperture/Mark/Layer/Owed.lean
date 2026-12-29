module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer.Convert

/-! Recover the actual residual responses from the weak-state tuple
estimate. The axial pads are evaluated on the same residual graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Occupation Bridge.Chain
open Relative.Weak
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Threshold (axial boxDensity)
open Qualification (amplitude)
open NearLeg (width)
open scoped ENNReal Classical




open Adaptive (source_plain lapse odd_lapse spaced_perm weakPrice weakPrice_nonneg weakPrice_perm_le padUnit tupleCost)

open Adaptive (around ring tuple_price_sum)

def nearPrice (θ : Length.Band) (ρ C : ℝ) {Λ : Finset Site}
    (r : ↥Λ → ℝ) (u : ↥Λ) (i : ℕ) (R : ℝ) (x : ↥Λ) : ℝ :=
  (4 * axial (XY.freeState θ) (2^i) * ∑ z ∈ ring Λ i x, pairResponse (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u z x +
    4 * C * NearLeg.width (XY.freeState θ) ρ i * ((2:ℝ)^i)^3 * Threshold.boxDensity (XY.freeState θ) (2^i) *
      response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u x) / R

/-- Good pads: on the axis at distance 2^i, with a quarter of the axial unit. -/
def GoodPads (θ : Length.Band) {Λ : Finset Site} (r : ↥Λ → ℝ)
    (h0 : (0:Site) ∈ Λ) (A : Finset ↥Λ) (f : Site → Site) (i : ℕ) : Prop :=
  ∀ x ∈ A, f x.val ∈ Λ ∧ ‖f x.val - x.val‖ = (2:ℝ)^i ∧
    axial (XY.freeState θ) (2^i) / 4 ≤ response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r x (retract h0 (f x.val))

theorem GoodPads.radius {θ : Length.Band} {Λ : Finset Site} {r : ↥Λ → ℝ}
    {h0 : (0:Site) ∈ Λ} {A : Finset ↥Λ} {f : Site → Site} {i : ℕ} (hA : GoodPads θ r h0 A f i)
    (hr : r ≤ 1) {x : ↥Λ} (hx : x ∈ A) :
    1/4 ≤ Real.sqrt (r x) ∧ 1/4 ≤ Real.sqrt (r (retract h0 (f x.val))) := by
  obtain ⟨h1,h2,h3⟩ := hA x hx
  have hv : (retract h0 (f x.val)).val = f x.val := retract_val h0 h1
  have hn : (((2^i:ℕ)):ℝ) ≤ ‖x.val - (retract h0 (f x.val)).val‖ := by
    rw [hv,norm_sub_rev,h2]; push_cast; rfl
  have := radius_of_pad θ hr h0 hn h3
  exact ⟨this.1,this.2.1⟩

/-- The prices of all tuples of good sites, as responses. -/
theorem owed {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : Length.Band, ∀ {Λ : Finset Site} {r : ↥Λ → ℝ} (h0 : (0:Site) ∈ Λ) {A : Finset ↥Λ}
      {u : ↥Λ} {f : Site → Site} {i : ℕ} {V R : ℝ}, 0 ≤ r → r ≤ 1 → 0 < V → 0 < R →
      GoodPads θ r h0 A f i → (∀ x ∈ A, R ≤ around (freeGraph (Length.Newton.Contact.nonneg θ) Λ) (ring Λ i) r x) →
      ∀ m : ℕ, ∑ t : Fin (m+2) → ↥A, weakPrice (Mark.state θ r h0) f (List.ofFn fun j => (t j).val.val)
          u.val (Real.sqrt (r u)) V ≤
        ((m:ℝ)+2) * (A.card:ℝ)^(m+1) * (4 * ∑ x ∈ A, response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u x) +
          V⁻¹ * ((((m:ℝ)+2) * (A.card:ℝ)^(m+1) + ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m) *
              ∑ x ∈ A, nearPrice θ ρ C r u i R x +
            ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m * (64 * ∑ x ∈ A, ∑ y ∈ A,
              pairResponse (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u (retract h0 (f y.val)) x)) := by
  obtain ⟨C,hC,hnear⟩ := near_pad hρ hρ'
  refine ⟨C,hC,?_⟩
  intro θ Λ r h0 A u f i V R hr0 hr1 hV hR hA hring m
  set G := freeGraph (Length.Newton.Contact.nonneg θ) Λ
  set J := Mark.state θ r h0
  have hu := Real.sqrt_nonneg (r u)
  have hn0 : (0:ℝ) ≤ A.card := Nat.cast_nonneg _
  have hdiag (x : ↥Λ) (hx : x ∈ A) :
      Real.sqrt (r u) * J.visit x.val u.val (f x.val) ≤ nearPrice θ ρ C r u i R x := by
    obtain ⟨h1,h2,_⟩ := hA x hx
    have hb := hnear θ h0 (x := x) (u := u) (f := f) (i := i) hr0 hr1 h1 h2 (hA.radius hr1 hx).1
    have hk : 0 ≤ Real.sqrt (r u) * J.visit x.val u.val (f x.val) :=
      mul_nonneg hu (J.nonneg _)
    rw [nearPrice,le_div_iff₀ hR,mul_comm]
    exact (mul_le_mul_of_nonneg_right (hring x hx) hk).trans hb
  have hoff (x y : ↥Λ) (hx : x ∈ A) (hy : y ∈ A) :
      Real.sqrt (r u) * J.visit x.val u.val (f y.val) ≤
        64 * pairResponse G r u (retract h0 (f y.val)) x := by
    have hv : (retract h0 (f y.val)).val = f y.val := retract_val h0 (hA y hy).1
    have := visit_response_le θ h0 (u := u) (b := retract h0 (f y.val)) (x := x)
      (hA.radius hr1 hy).2 (hA.radius hr1 hx).1 hr0
    rwa [hv] at this
  have hpair (x : ↥Λ) (hx : x ∈ A) : Real.sqrt (r u) * J.pair x.val u.val ≤ 4 * response G r u x :=
    pair_response_le θ h0 (hA.radius hr1 hx).1
  rw [tuple_price_sum J f A u.val (Real.sqrt (r u)) V m]
  have hVi : 0 ≤ V⁻¹ := (inv_pos.mpr hV).le
  have hpr (x y : ↥Λ) : 0 ≤ pairResponse G r u (retract h0 (f y.val)) x := pairResponse_nonneg _ hr0 _ _ _
  have hnp (x : ↥Λ) (hx : x ∈ A) : 0 ≤ nearPrice θ ρ C r u i R x :=
    (mul_nonneg hu (J.nonneg _)).trans (hdiag x hx)
  have hS1 : ∑ x ∈ A, Real.sqrt (r u) * J.pair x.val u.val ≤ 4 * ∑ x ∈ A, response G r u x := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hpair
  have hS2 : ∑ x ∈ A, Real.sqrt (r u) * J.visit x.val u.val (f x.val) ≤
      ∑ x ∈ A, nearPrice θ ρ C r u i R x := Finset.sum_le_sum hdiag
  have hS3 : ∑ x ∈ A, ∑ y ∈ A, Real.sqrt (r u) * J.visit x.val u.val (f y.val) ≤
      ∑ x ∈ A, nearPrice θ ρ C r u i R x +
        64 * ∑ x ∈ A, ∑ y ∈ A, pairResponse G r u (retract h0 (f y.val)) x := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.add_sum_erase A _ hx]
    have h₁ : ∑ y ∈ A.erase x, Real.sqrt (r u) * J.visit x.val u.val (f y.val) ≤
        64 * ∑ y ∈ A, pairResponse G r u (retract h0 (f y.val)) x := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun y hy => hoff x y hx (Finset.mem_of_mem_erase hy)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun y _ _ => mul_nonneg (by norm_num) (hpr x y)
    exact add_le_add (hdiag x hx) h₁
  have hc1 : (0:ℝ) ≤ ((m:ℝ)+2) * (A.card:ℝ)^(m+1) := by positivity
  have hc2 : (0:ℝ) ≤ ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m := by positivity
  have hsum : 0 ≤ ∑ x ∈ A, nearPrice θ ρ C r u i R x := Finset.sum_nonneg hnp
  refine add_le_add (mul_le_mul_of_nonneg_left hS1 hc1) (mul_le_mul_of_nonneg_left ?_ hVi)
  calc ((m:ℝ)+2) * (A.card:ℝ)^(m+1) * ∑ x ∈ A, Real.sqrt (r u) * J.visit x.val u.val (f x.val) +
        ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m *
          ∑ x ∈ A, ∑ y ∈ A, Real.sqrt (r u) * J.visit x.val u.val (f y.val)
      ≤ ((m:ℝ)+2) * (A.card:ℝ)^(m+1) * ∑ x ∈ A, nearPrice θ ρ C r u i R x +
        ((m:ℝ)+2) * ((m:ℝ)+1) * (A.card:ℝ)^m * (∑ x ∈ A, nearPrice θ ρ C r u i R x +
          64 * ∑ x ∈ A, ∑ y ∈ A, pairResponse G r u (retract h0 (f y.val)) x) :=
        add_le_add (mul_le_mul_of_nonneg_left hS2 hc1) (mul_le_mul_of_nonneg_left hS3 hc2)
    _ = _ := by ring
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer
end
