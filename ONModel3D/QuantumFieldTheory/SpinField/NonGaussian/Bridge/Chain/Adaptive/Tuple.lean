module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Lapse

/-! A separated odd tuple of later marks. Every splitting of its signs is
exchanged at the weak leg, and the weak-leg price of a splitting is at most the
price of the whole tuple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Relative.Weak Relative
open StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial boxDensity betaChi_pos)
open NearLeg (width)
open Qualification (amplitude)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ} {Λ : Finset Site} {r : ↥Λ → ℝ}

/-- The receiving unit of the pads. -/
def padUnit (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (j : ℕ) (C : ℝ) : ℝ :=
  C * boxDensity ν (2^j) * width ν ρ j / axial ν (2^j)

/-- The price of one separated tuple, without its weak leg. -/
def tupleCost (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (m ℓ j : ℕ) (C : ℝ) : ℝ :=
  C * ((72 * amplitude ν (ℓ/4))^(m-1) * axial ν ℓ * padUnit ν ρ j C +
    (72 * amplitude ν (ℓ/4))^(m-1) *
      (72 * amplitude ν (ℓ/4) * axial ν (2^j) + width ν ρ j * boxDensity ν ℓ))

theorem retract_map (h0 : (0:Site) ∈ Λ) (L : List ↥Λ) :
    (L.map Subtype.val).map (retract h0) = L := by
  rw [List.map_map]
  refine (List.map_congr_left fun z _ => ?_).trans (List.map_id L)
  exact Subtype.ext (retract_val h0 z.property)

theorem read_word (h0 : (0:Site) ∈ Λ) (X Y : List ↥Λ) (u t : ↥Λ) :
    (state r h0).read (Weak.source (X.map Subtype.val) (Y.map Subtype.val) u.val t.val) =
      XY.fourier (freeGraph betaChi_pos.le Λ).charge ((freeGraph betaChi_pos.le Λ).weaken r)
        ((labels X / labels Y)^2 / (evaluation u * evaluation t)) := by
  have hu : retract h0 u.val = u := Subtype.ext (retract_val h0 u.property)
  have ht : retract h0 t.val = t := Subtype.ext (retract_val h0 t.property)
  simp only [state,State.ofGraph,Weak.source,map_div,map_mul,map_pow,relabel_evaluation,
    relabel_labels,retract_map h0,hu,ht]

theorem sum_perm_le {X Y L : List Site} {F : Site → ℝ} (hF : ∀ x, 0 ≤ F x)
    (h : L.Perm (X++Y)) : (X.map F).sum ≤ (L.map F).sum := by
  rw [(h.map F).sum_eq,List.map_append,List.sum_append]
  exact le_add_of_nonneg_right (List.sum_nonneg fun s hs => by
    obtain ⟨x,-,hx⟩ := List.mem_map.mp hs
    rw [← hx]
    exact hF x)

theorem weakPrice_perm_le {J : Relative.Weak.State} {f : Site → Site} {X Y L : List Site} {w : Site}
    {a V : ℝ} (ha : 0 ≤ a) (hV : 0 ≤ V) (h : L.Perm (X++Y)) :
    weakPrice J f X w a V ≤ weakPrice J f L w a V := by
  unfold weakPrice
  have hn (x y : Site) : 0 ≤ a * J.visit x w (f y) := mul_nonneg ha (J.nonneg _)
  have hin (x : Site) (M : List Site) : 0 ≤ (M.map fun y => a * J.visit x w (f y)).sum :=
    List.sum_nonneg fun s hs => by
      obtain ⟨y,-,hy⟩ := List.mem_map.mp hs
      rw [← hy]
      exact hn x y
  refine add_le_add (sum_perm_le (fun x => mul_nonneg ha (J.nonneg _)) h)
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hV))
  calc (X.map fun x => (X.map fun y => a * J.visit x w (f y)).sum).sum
      ≤ (X.map fun x => (L.map fun y => a * J.visit x w (f y)).sum).sum :=
        List.sum_le_sum fun x _ => sum_perm_le (fun y => hn x y) h
    _ ≤ (L.map fun x => (L.map fun y => a * J.visit x w (f y)).sum).sum :=
        sum_perm_le (fun x => hin x L) h

theorem spaced_perm {P P' : List Site} {t : Site} {d l : ℕ} (s : Spaced P t d l)
    (h : P.Perm P') : Spaced P' t d l :=
  ⟨s.pos,s.le,(h.pairwise_iff fun {_ _} hf => by
      unfold Dipole.Label.Far at hf ⊢
      rwa [dist_comm]).mp s.spread,
    fun x hx => s.last x (h.mem_iff.mpr hx)⟩

/-- An odd separated tuple of later marks after the radii r. -/
theorem tuple_bound (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (m : ℕ) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ ∀ {Λ : Finset Site} {r : ↥Λ → ℝ} (h0 : (0:Site) ∈ Λ)
      {w : List ↥Λ} {t u : ↥Λ} {f : Site → Site} {ℓ j : ℕ},
      0 ≤ r → r ≤ 1 → w.length = m → Odd m → Spaced (w.map Subtype.val) t.val (D*ℓ) ℓ →
      4 * 2^j ≤ ℓ → (∀ z ∈ w, f z.val ∈ Λ ∧ ‖f z.val - z.val‖ = (2:ℝ)^j) →
      (∀ z ∈ w, axial ν (2^j) / 4 ≤ (state r h0).pair z.val (f z.val)) →
      ∫ h, (w.map fun x => lapse r x h).prod ∂Marked.law (freeGraph betaChi_pos.le Λ) r u t ≤
        4^m / axial ν (2^j) * tupleCost ν ρ m ℓ j C *
          weakPrice (state r h0) f (w.map Subtype.val) u.val (Real.sqrt (r u)) (padUnit ν ρ j C) := by
  obtain ⟨D,C,hD,hC,hsep⟩ := separate hν hρ hρ' m
  refine ⟨D,C,hD,hC,?_⟩
  intro Λ r h0 w t u f ℓ j hr0 hr1 hw hm s hj hf hd
  have hU := Threshold.axial_pos hν (2^j)
  have hV : 0 ≤ padUnit ν ρ j C := (div_pos (mul_pos (mul_pos hC
    (Threshold.boxDensity_pos hν (by positivity))) (NearLeg.width_pos hν ρ j)) hU).le
  have hT : 0 ≤ tupleCost ν ρ m ℓ j C := by
    have hW : 0 ≤ 72 * amplitude ν (ℓ/4) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have := Threshold.axial_nonneg hν ℓ
    have := Threshold.axial_nonneg hν (2^j)
    have := (NearLeg.width_pos hν ρ j).le
    have := (Threshold.boxDensity_pos hν s.pos).le
    unfold tupleCost
    positivity
  have hP := weakPrice_nonneg (J := state r h0) (f := f) (X := w.map Subtype.val) (w := u.val)
    (Real.sqrt_nonneg (r u)) hV
  refine odd_lapse _ hr0 u t w (by rwa [hw]) (by positivity) fun X Y hp hb => ?_
  have hp' : (w.map Subtype.val).Perm (X.map Subtype.val ++ Y.map Subtype.val) := by
    rw [← List.map_append]; exact hp.map _
  have hmem (z : ↥Λ) (hz : z ∈ X) : z ∈ w := hp.mem_iff.mpr (List.mem_append_left Y hz)
  have hsX := hsep h0 (u := u) hr0 hr1 (spaced_perm s hp') (by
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
  rw [read_word h0] at hsX
  set F := XY.fourier (freeGraph betaChi_pos.le Λ).charge ((freeGraph betaChi_pos.le Λ).weaken r)
    ((labels X / labels Y)^2 / (evaluation u * evaluation t))
  have hF : 0 ≤ F := (state r h0).nonneg _ |>.trans_eq (read_word h0 X Y u t)
  have hsX' : (1/4:ℝ)^m * (Real.sqrt (r u) * F * axial ν (2^j)) ≤ tupleCost ν ρ m ℓ j C *
      weakPrice (state r h0) f (X.map Subtype.val) u.val (Real.sqrt (r u)) (padUnit ν ρ j C) := hsX
  have hle := weakPrice_perm_le (J := state r h0) (f := f) (w := u.val)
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
    _ = 4^m / axial ν (2^j) * ((1/4:ℝ)^m * (Real.sqrt (r u) * F * axial ν (2^j))) := by
        field_simp
        rw [mul_assoc,← mul_pow]
        norm_num
    _ ≤ 4^m / axial ν (2^j) * (tupleCost ν ρ m ℓ j C *
          weakPrice (state r h0) f (X.map Subtype.val) u.val (Real.sqrt (r u)) (padUnit ν ρ j C)) :=
        mul_le_mul_of_nonneg_left hsX' (by positivity)
    _ ≤ 4^m / axial ν (2^j) * tupleCost ν ρ m ℓ j C *
          weakPrice (state r h0) f (w.map Subtype.val) u.val (Real.sqrt (r u)) (padUnit ν ρ j C) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hle (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
