module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Projection
import Mathlib.Tactic.Ring

/-! A vector prepared on both sides of the split is a sum of one-sided
readings applied to coefficients of the common record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection

open Critical (Spacing)
open Filter
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Contact.Outer.Multiply
open Hole (Reading)
open Law (Words root reference)
open scoped Topology ComplexConjugate InnerProductSpace

variable {V : Ultrafilter Index} {a : ℕ → Spacing} {X Y : Set ℂ} {hd : Disjoint X Y}

/-- All readings in the set ignore the digits in one region. -/
def Avoids (V : Ultrafilter Index) (a : ℕ → Spacing) (D : Set ℂ) (S : Set (ℕ → Reading)) : Prop :=
  ∀ b ∈ S, Law.Outside V a D (fun p => (b p.1).wave p)

theorem read_op (V : Ultrafilter Index) (b : ℕ → Reading) :
    Magnetic.op V b = Law.op V (fun p => (b p.1).wave p) (fun p w => (b p.1).abs_wave_le_one p w) := rfl

theorem read_commute (V : Ultrafilter Index) (b c : ℕ → Reading) :
    Commute (Magnetic.op V b) (Magnetic.op V c) :=
  Law.op_read V _ (fun p w => (b p.1).abs_wave_le_one p w) c

theorem read_slot {D : Set ℂ} {b : ℕ → Reading} (hb : Law.Outside V a D (fun p => (b p.1).wave p))
    {x : H V} (hx : x ∈ slots V a X Y hd D) : Magnetic.op V b x ∈ slots V a X Y hd D :=
  op_slot (fun p w => (b p.1).abs_wave_le_one p w) hb hx

theorem slots_mono {D E : Set ℂ} (h : D ⊆ E) : slots V a X Y hd E ⊆ slots V a X Y hd D := by
  rintro _ ⟨ξ, f, hf, rfl⟩
  exact ⟨ξ, f, hf.mono fun p hp => ⟨hp.1.mono h, hp.2⟩, rfl⟩

private theorem root_norm_sq (p : Index) (f : Words p → ℂ) (v : Wave.Layer p)
    (hv : ∀ w, v w = f w * (root a X Y hd).val p w) :
    ‖v‖^2 = ∑ w, reference a X Y p w * ‖f w‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hv, norm_mul, mul_pow, Law.root_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Law.reference_nonneg ..), mul_comm]

private theorem weighted (p : Index) {u v : Wave.Layer p} (f g : Words p → ℂ)
    (hu : ∀ w, u w = f w * (root a X Y hd).val p w) (hv : ∀ w, v w = g w * (root a X Y hd).val p w) :
    ⟪u, v⟫_ℂ = ∑ w, (reference a X Y p w : ℂ) * (conj (f w) * g w) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [RCLike.inner_apply]
  change v w * conj (u w) = _
  rw [hu, hv, map_mul, Law.root_apply, Complex.conj_ofReal]
  have h : ((√(reference a X Y p w) : ℝ) : ℂ) * ((√(reference a X Y p w) : ℝ) : ℂ) =
      (reference a X Y p w : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Law.reference_nonneg ..)]
  rw [← h]
  ring

set_option maxHeartbeats 800000 in
private theorem pair {b c : ℕ → Reading} (hb : Law.Outside V a Y (fun p => (b p.1).wave p))
    (hc : Law.Outside V a X (fun p => (c p.1).wave p)) {y : H V} (hy : y ∈ slots V a X Y hd X) :
    ∃ z ∈ slots V a X Y hd (X ∪ Y), ∀ x ∈ slots V a X Y hd Y,
      ⟪Magnetic.op V c x, Magnetic.op V b y⟫_ℂ = ⟪x, Magnetic.op V b z⟫_ℂ := by
  classical
  obtain ⟨ξ, F, hF, rfl⟩ := hy
  let good (p : Index) : Prop := ignores a X p (F p) ∧
    (∀ x y, Wave.rest (Law.bits a X p) x = Wave.rest (Law.bits a X p) y → (c p.1).wave p x = (c p.1).wave p y) ∧
    ∀ w, ξ.val p w = F p w * (root a X Y hd).val p w
  have h (p : Index) : ∃ z : Words p → ℂ,
      (∑ w, reference a X Y p w * ‖z w‖^2) ≤ ‖ξ.val p‖^2 ∧ (good p → ignores a (X ∪ Y) p z ∧
        ∀ g : Words p → ℂ, ignores a Y p g →
          (∑ w, (reference a X Y p w : ℂ) * (g w * (((c p.1).wave p w : ℂ) * F p w))) =
            ∑ w, (reference a X Y p w : ℂ) * (g w * z w)) := by
    by_cases hp : good p
    · obtain ⟨z, hz, hn, hg⟩ := project a X Y hd p (fun w => ((c p.1).wave p w : ℂ) * F p w)
        (fun x y he => congrArg₂ (· * ·) (congrArg Complex.ofReal (hp.2.1 x y he)) (hp.1 x y he))
      refine ⟨z, hn.trans ?_, fun _ => ⟨hz, hg⟩⟩
      rw [root_norm_sq p (F p) (ξ.val p) hp.2.2]
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Law.reference_nonneg ..)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) ((c p.1).abs_wave_le_one p w)) 2
    · exact ⟨0, by simp, fun h => (hp h).elim⟩
  choose z hn hz using h
  obtain ⟨C, hC⟩ := ξ.property
  let ζ : Ultra.sections Wave.Layer := ⟨fun p => WithLp.toLp 2 fun w => z p w * (root a X Y hd).val p w, C,
    fun p => (le_of_sq_le_sq ((root_norm_sq p (z p) _ fun _ => rfl).trans_le (hn p))
      (norm_nonneg _)).trans (hC p)⟩
  have hgood : ∀ᶠ p in V, good p := by
    filter_upwards [hF, hc] with p h₁ h₂ using ⟨h₁.1, h₂, h₁.2⟩
  refine ⟨Ultra.vector V ζ, ⟨ζ, z, hgood.mono fun p hp => ⟨(hz p hp).1, fun _ => rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨η, G, hG, rfl⟩
  rw [Magnetic.op, Magnetic.op, Ultra.operator_vector, Ultra.operator_vector, Ultra.operator_vector]
  refine tendsto_nhds_unique (Ultra.inner_vector V _ _) ((Ultra.inner_vector V _ _).congr' ?_)
  filter_upwards [hgood, hG, hb] with p hp hq hbp
  have row (e : ℕ → Reading) (v : Ultra.sections Wave.Layer) (w : Words p) :
      (Ultra.act (Reading.multiplier e) v).val p w = ((e p.1).wave p w : ℂ) * v.val p w :=
    Law.row_apply (fun p => (e p.1).wave p) p (v.val p) w
  rw [weighted p (G p) (fun w => ((b p.1).wave p w : ℂ) * z p w) hq.2 fun w => by rw [row, mul_assoc],
    weighted p (fun w => ((c p.1).wave p w : ℂ) * G p w) (fun w => ((b p.1).wave p w : ℂ) * F p w)
      (fun w => by rw [row, hq.2, mul_assoc]) (fun w => by rw [row, hp.2.2, mul_assoc])]
  have he := (hz p hp).2 (fun w => conj (G p w) * ((b p.1).wave p w : ℂ)) fun x y h =>
    congrArg₂ (· * ·) (congrArg _ (hq.1 x y h)) (congrArg Complex.ofReal (hbp x y h))
  refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (he.symm.trans (Finset.sum_congr rfl fun w _ => ?_))
  · ring
  · rw [map_mul, Complex.conj_ofReal]
    ring

theorem wide_of_sides {S T : Set (ℕ → Reading)} (hS : Avoids V a Y S) (hT : Avoids V a X T) {v : H V}
    (h₁ : v ∈ closed (applied (ops V S) (slots V a X Y hd X)))
    (h₂ : v ∈ closed (applied (ops V T) (slots V a X Y hd Y))) : v ∈ wide V a X Y hd S T := by
  refine meet ?_ ?_ ?_ h₁ h₂
  · rintro _ ⟨_, ⟨b, hb, rfl⟩, z, hz, rfl⟩
    exact read_slot (hS b hb) (slots_mono Set.subset_union_right hz)
  · rintro _ ⟨_, ⟨c, hc, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨b, hb, rfl⟩, _, read_slot (hT c hc) (slots_mono Set.subset_union_left hz),
      swap (read_commute V b c) z⟩
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ y hy
    exact pair (hS b hb) (hT c hc) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection
