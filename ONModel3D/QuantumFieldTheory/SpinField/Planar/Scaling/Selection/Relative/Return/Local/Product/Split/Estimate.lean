module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Uniform.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Bound.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Uniform.Control
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Slice.Expansion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing ordinary covariance estimates over the finitely many
contributors controls the actual formal defect on a whole jet. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation (covariance size_add)
open Letter.Packet.Field
open Letter.Period.Local.Control (size_mono size_smul)
open Letter.Period.Mark.Slice (box_down)
open Band.Path (amount amount_nonneg amount_term_le)
open UniqueCFT.Rigidity.Arc (Jet)
open MvPowerSeries Finset Filter
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "Degree" => Fin r →₀ ℕ
local notation "T" => s.dynamics.T s.dynamics.potential

private def covarianceMap (f : regular v.fixed) (d : Degree) : Module.End ℝ (regular v.fixed) where
  toFun g := covariance T f g d
  map_add' g h := by
    have hadd (x y z : regular v.fixed) : times x (y+z) = times x y + times x z :=
      map_add (multiply x) y z
    simp only [covariance, convolve, hadd, map_add, Finset.sum_add_distrib]
    abel
  map_smul' c g := covariance_scale_right c f g d

private theorem size_zero {k p : ℕ} :
    Moment.size v.fixed k p (0 : regular v.fixed).val = 0 := by
  simpa using size_smul k p (0 : ℝ) (0 : regular v.fixed)

private theorem size_list_sum {k p : ℕ} (hp : 2 ≤ p) {I : Type*}
    (L : List I) (F : I → regular v.fixed) :
    Moment.size v.fixed k p (L.map F).sum.val ≤
      (L.map fun a => Moment.size v.fixed k p (F a).val).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, size_zero, le_refl]
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (size_add k hp (F a) (L.map F).sum).trans (add_le_add_right ih _)

private theorem price_prod {I : Type*} (J : List I) (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (h : ∀ i ∈ J, a i ≤ b i) : (J.map a).prod ≤ (J.map b).prod := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    have hl : 0 ≤ (J.map a).prod := List.prod_nonneg fun x hx => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact ha j
    exact mul_le_mul (h i (List.mem_cons_self ..))
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj)) hl (hb i)

private theorem size_finset_sum {k p : ℕ} (hp : 2 ≤ p) {I : Type*}
    (D : Finset I) (F : I → regular v.fixed) :
    Moment.size v.fixed k p (∑ i ∈ D, F i).val ≤ ∑ i ∈ D, Moment.size v.fixed k p (F i).val :=
  Finset.le_sum_of_subadditive (fun x : regular v.fixed => Moment.size v.fixed k p x.val)
    (by rw [size_zero]) (size_add k hp) D F

private theorem split_size {I : Type*} [DecidableEq I] (J : List I) (hJ : J.Nodup)
    (M k p l q : ℕ) (hp : 2 ≤ p)
    (f : Test) (g : I → Test) (x : I → Site)
    (W : ℝ) (hW : 0 ≤ W)
    (h : ∀ d ∈ Jet.box (Fin r) M, ∀ (F : regular v.fixed) (G : I → regular v.fixed),
      Moment.size v.fixed k p (covariance T F (grouped v.estimates v.homogeneous J G x) d).val ≤
        W * Moment.size v.fixed l q F.val *
          (J.map fun i => Moment.size v.fixed l q (G i).val).prod) :
    amount v M k p (splitError s J f g x) ≤
      (∑ d ∈ Jet.box (Fin r) M, ∑ a ∈ antidiagonal d, ∑ b ∈ antidiagonal a.1,
        ((choices J b.1).length : ℝ)) * W *
        (amount v M l q f * (J.map fun i => amount v M l q (g i)).prod) := by
  let C := W * (amount v M l q f * (J.map fun i => amount v M l q (g i)).prod)
  rw [show _ * W * _ = _ * C by dsimp only [C]; ring, Finset.sum_mul]
  unfold amount
  apply Finset.sum_le_sum
  intro d hd
  rw [splitError_term, Finset.sum_mul]
  refine (size_finset_sum hp _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [Finset.sum_mul]
  refine (size_finset_sum hp _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  have ha' := HasAntidiagonal.mem_antidiagonal.mp ha
  have hb' := HasAntidiagonal.mem_antidiagonal.mp hb
  have hd₁ : a.1 ∈ Jet.box (Fin r) M := box_down hd (le_self_add.trans_eq ha')
  have hd₂ : a.2 ∈ Jet.box (Fin r) M := box_down hd (le_add_self.trans_eq ha')
  have hb₁ : b.1 ∈ Jet.box (Fin r) M := box_down hd₁ (le_self_add.trans_eq hb')
  have hb₂ : b.2 ∈ Jet.box (Fin r) M := box_down hd₁ (le_add_self.trans_eq hb')
  rw [grouped_choices s J hJ]
  change Moment.size v.fixed k p ((covarianceMap s (term a.2 f) b.2) _).val ≤ _
  rw [map_list_sum, List.map_map]
  refine (size_list_sum hp _ _).trans ?_
  have hprice (c : I → Degree) (hc : c ∈ choices J b.1) :
      Moment.size v.fixed k p
          ((covarianceMap s (term a.2 f) b.2)
            (grouped v.estimates v.homogeneous J (fun i => term (c i) (g i)) x)).val ≤ C := by
    have hprod := price_prod J
      (fun i => Moment.size v.fixed l q (term (c i) (g i)).val)
      (fun i => amount v M l q (g i)) (fun _ => Moment.size_nonneg ..)
      (fun _ => amount_nonneg ..) (fun i hi =>
        amount_term_le (box_down hb₁ (choices_le J hc i hi)) l q (g i))
    refine (h b.2 hb₂ (term a.2 f) (fun i => term (c i) (g i))).trans ?_
    calc
      _ ≤ (W * amount v M l q f) * (J.map fun i => amount v M l q (g i)).prod :=
        mul_le_mul (mul_le_mul_of_nonneg_left (amount_term_le hd₂ l q f) hW) hprod
          (List.prod_nonneg fun z hz => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
            exact Moment.size_nonneg ..)
          (mul_nonneg hW (amount_nonneg ..))
      _ = C := by simp only [C, mul_assoc]
  let L := choices J b.1
  have hL (D : List (I → Degree)) (hD : ∀ c ∈ D, c ∈ L) :
      (D.map fun c => Moment.size v.fixed k p
        ((covarianceMap s (term a.2 f) b.2)
          (grouped v.estimates v.homogeneous J (fun i => term (c i) (g i)) x)).val).sum ≤
        (D.length : ℝ) * C := by
    induction D with
    | nil => simp
    | cons c D ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      rw [add_comm _ C]
      exact add_le_add (hprice c (hD c (List.mem_cons_self ..)))
        (ih fun z hz => hD z (List.mem_cons_of_mem _ hz))
  exact hL L fun _ hc => hc

set_option maxHeartbeats 900000 in
theorem splitError_amount {I : Type*} [DecidableEq I] (J : List I) (hJ : J.Nodup)
    (K₀ M k p w : ℕ) (hp : 2 ≤ p) :
    ∃ l q : ℕ, 2 ≤ q ∧ ∃ C ≥ (0:ℝ),
      ∀ᶠ n in atTop, ∀ (f : Test) (g : I → Test) (x : I → Site),
      (∀ i ∈ J, ∀ j ∈ J, ‖x i‖ ≤ (K₀:ℝ)*‖x j‖) →
      (∀ d ∈ Jet.box (Fin r) M, ∀ i ∈ J, (threshold m K₀ d.degree n : ℝ) < ‖x i‖) →
      amount v M k p (splitError s J f g x) ≤
        C * (Orbit.weight w n)⁻¹ *
          (amount v M l q f * (J.map fun i => amount v M l q (g i)).prod) := by
  have h₀ : term 0 s.dynamics.potential = 0 := s.dynamics.initial
  have hT := (s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches
  choose L P hP N hN using
    fun d : Degree => actual_far_controlled v.screen v.homogeneous h₀ hT K₀ J d k p w hp
  let D := Jet.box (Fin r) M
  let l := D.sup L
  let q := max 2 (D.sup P)
  let C : ℝ := ∑ d ∈ D, ∑ a ∈ antidiagonal d, ∑ b ∈ antidiagonal a.1,
    ((choices J b.1).length : ℝ)
  refine ⟨l,q,le_max_left ..,C,?_,?_⟩
  · exact Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine eventually_atTop.mpr ⟨D.sup N,?_⟩
  intro n hn f g x hx hfar
  have hW : 0 ≤ (Orbit.weight w n)⁻¹ := inv_nonneg.mpr (zero_le_one.trans (weight_one ..))
  apply split_size s J hJ M k p l q hp f g x _ hW
  intro d hd F G
  have hNd : N d ≤ n := (Finset.le_sup (f := N) hd).trans hn
  have hLd : L d ≤ l := Finset.le_sup hd
  have hPd : P d ≤ q := (Finset.le_sup (f := P) hd).trans (le_max_right ..)
  have hcost (z : regular v.fixed) :
      Moment.size v.fixed (L d) (P d) z.val ≤ Moment.size v.fixed l q z.val :=
    size_mono (hP d) hPd hLd z
  refine (hN d n hNd F G x hx (hfar d hd)).trans ?_
  apply mul_le_mul (mul_le_mul_of_nonneg_left (hcost F) hW)
  · exact price_prod J _ _ (fun _ => Moment.size_nonneg ..) (fun _ => Moment.size_nonneg ..)
      (fun i _ => hcost (G i))
  · apply List.prod_nonneg
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact Moment.size_nonneg ..
  · exact mul_nonneg hW (Moment.size_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
