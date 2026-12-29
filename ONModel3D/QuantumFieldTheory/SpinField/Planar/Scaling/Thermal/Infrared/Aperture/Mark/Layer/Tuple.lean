module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label.Separate

/-! A separated odd tuple of later marks with an intact short
dipole at each site. Both ordinary endpoints retain their actual
residual radii. -/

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
theorem tuple_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (m : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ ∀ θ : Length.Band, ∀ {Λ : Finset Site} {r : ↥Λ → ℝ} (h0 : (0:Site) ∈ Λ)
      {w : List ↥Λ} {t u : ↥Λ} {f : Site → Site} {ℓ j : ℕ},
      0 ≤ r → r ≤ 1 → w.length = m → Odd m → Spaced (w.map Subtype.val) t.val (D*ℓ) ℓ →
      4 * 2^j ≤ ℓ → (∀ z ∈ w, f z.val ∈ Λ ∧ ‖f z.val - z.val‖ = (2:ℝ)^j) →
      (∀ z ∈ w, axial (XY.freeState θ) (2^j) / 4 ≤ (Mark.state θ r h0).pair z.val (f z.val)) →
      ∫ h, (w.map fun x => lapse r x h).prod ∂Marked.law (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u t ≤
        4^m / axial (XY.freeState θ) (2^j) * tupleCost (XY.freeState θ) ρ m ℓ j C *
          weakPrice (Mark.state θ r h0) f (w.map Subtype.val) u.val (Real.sqrt (r u)) (padUnit (XY.freeState θ) ρ j C) := by
  obtain ⟨D,C,hD,hC,hsep⟩ := Mark.Label.separate hρ hρ' m
  refine ⟨D,C,hD,hC,?_⟩
  intro θ Λ r h0 w t u f ℓ j hr0 hr1 hw hm s hj hf hd
  have hU := (Length.Return.Active.band θ).axial_pos (2^j)
  have hV : 0 ≤ padUnit (XY.freeState θ) ρ j C := (div_pos (mul_pos (mul_pos hC
    ((Length.Return.Active.band θ).A_pos (by positivity))) ((Length.Return.Active.band θ).width_pos ρ j)) hU).le
  have hT : 0 ≤ tupleCost (XY.freeState θ) ρ m ℓ j C := by
    have hW : 0 ≤ 72 * amplitude (XY.freeState θ) (ℓ/4) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have := (Length.Return.Active.band θ).axial_nonneg ℓ
    have := (Length.Return.Active.band θ).axial_nonneg (2^j)
    have := ((Length.Return.Active.band θ).width_pos ρ j).le
    have : 0 ≤ boxDensity (XY.freeState θ) ℓ := ((Length.Return.Active.band θ).A_pos s.pos).le
    unfold tupleCost
    positivity
  have hP := weakPrice_nonneg (J := Mark.state θ r h0) (f := f) (X := w.map Subtype.val) (w := u.val)
    (Real.sqrt_nonneg (r u)) hV
  refine odd_lapse _ hr0 u t w (by rwa [hw]) (by positivity) fun X Y hp hb => ?_
  have hp' : (w.map Subtype.val).Perm (X.map Subtype.val ++ Y.map Subtype.val) := by
    rw [← List.map_append]; exact hp.map _
  have hmem (z : ↥Λ) (hz : z ∈ X) : z ∈ w := hp.mem_iff.mpr (List.mem_append_left Y hz)
  have hsX := hsep θ h0 (u := u) hr0 hr1 (spaced_perm s hp') (by
      rw [List.length_map,List.length_map,← List.length_append,← hp.length_eq,hw])
    (by rw [List.length_map,List.length_map]; exact hb) hj
    (fun z hz => by
      rcases List.mem_append.mp hz with h | h <;>
      · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h
        exact y.property)
    t.property
    (fun z hz => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact hf y (hmem y hy))
    (fun z hz => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact hd y (hmem y hy))
  rw [Mark.read_word θ h0] at hsX
  set F := XY.fourier (freeGraph (Length.Newton.Contact.nonneg θ) Λ).charge ((freeGraph (Length.Newton.Contact.nonneg θ) Λ).weaken r)
    ((labels X / labels Y)^2 / (evaluation u * evaluation t))
  have hF : 0 ≤ F := (Mark.state θ r h0).nonneg _ |>.trans_eq (Mark.read_word θ h0 X Y u t)
  have hsX' : (1/4:ℝ)^m * (Real.sqrt (r u) * F * axial (XY.freeState θ) (2^j)) ≤ tupleCost (XY.freeState θ) ρ m ℓ j C *
      weakPrice (Mark.state θ r h0) f (X.map Subtype.val) u.val (Real.sqrt (r u)) (padUnit (XY.freeState θ) ρ j C) := hsX
  have hle := weakPrice_perm_le (J := Mark.state θ r h0) (f := f) (w := u.val)
    (Real.sqrt_nonneg (r u)) hV hp'
  have hprod : ((X ++ Y).map r).prod ≤ 1 := by
    induction (X ++ Y) with
    | nil => simp
    | cons z L ih =>
      simp only [List.map_cons,List.prod_cons]
      have h1 : r z ≤ 1 := hr1 z
      have h2 : 0 ≤ (L.map r).prod := List.prod_nonneg fun s hs => by
        obtain ⟨y,-,rfl⟩ := List.mem_map.mp hs
        exact hr0 y
      calc r z * (L.map r).prod ≤ 1 * 1 := mul_le_mul h1 ih h2 zero_le_one
        _ = 1 := one_mul 1
  have hprod0 : 0 ≤ ((X ++ Y).map r).prod := List.prod_nonneg fun s hs => by
    obtain ⟨y,-,rfl⟩ := List.mem_map.mp hs
    exact hr0 y
  have ht1 : Real.sqrt (r t) ≤ 1 := Real.sqrt_le_one.mpr (hr1 t)
  have hu0 := Real.sqrt_nonneg (r u)
  calc Real.sqrt (r u) * Real.sqrt (r t) * ((X ++ Y).map r).prod * F
      ≤ Real.sqrt (r u) * 1 * 1 * F := by
        gcongr
    _ = 4^m / axial (XY.freeState θ) (2^j) * ((1/4:ℝ)^m * (Real.sqrt (r u) * F * axial (XY.freeState θ) (2^j))) := by
        field_simp
        rw [mul_assoc,← mul_pow]
        norm_num
    _ ≤ 4^m / axial (XY.freeState θ) (2^j) * (tupleCost (XY.freeState θ) ρ m ℓ j C *
          weakPrice (Mark.state θ r h0) f (X.map Subtype.val) u.val (Real.sqrt (r u)) (padUnit (XY.freeState θ) ρ j C)) :=
        mul_le_mul_of_nonneg_left hsX' (by positivity)
    _ ≤ 4^m / axial (XY.freeState θ) (2^j) * tupleCost (XY.freeState θ) ρ m ℓ j C *
          weakPrice (Mark.state θ r h0) f (w.map Subtype.val) u.val (Real.sqrt (r u)) (padUnit (XY.freeState θ) ρ j C) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer
end
