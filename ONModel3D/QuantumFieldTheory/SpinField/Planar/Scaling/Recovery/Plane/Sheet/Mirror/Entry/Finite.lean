module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Pairing

/-! The finite matrix entry of a matrix unit on two cylinder vectors.
The untouched bits must agree before the reduced entry contributes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane (Bit data sample)
open Scaling.Equator.Plane.Bridge (Row)
open Finset UniqueCFT.Entropy
open scoped InnerProductSpace

variable {s t : Finset Bit} {p : Index}

private theorem sample_coord {u : Finset Bit} (h : u ⊆ Patch.total p)
    (a : Row u) (q : Row (Patch.total p)) :
    (Plane.sampleAtom p a).ofLp q = if Wave.restrictBits h q = a then Wave.state.val p q else 0 := by
  rw [Plane.sampleAtom,dite_eq_left h]

private theorem replace_test (hd : Disjoint s t) (h : s ∪ t ⊆ Patch.total p)
    (y : Row s) (a b : Row (s ∪ t)) (q : Row (Patch.total p))
    (hq : Wave.restrictBits h q = a) :
    Wave.restrictBits h (Edge.Coarse.replace (subset_union_left.trans h) y q) = b ↔
      Wave.restrictBits subset_union_left b = y ∧
        Wave.restrictBits subset_union_right a = Wave.restrictBits subset_union_right b := by
  let q' := Edge.Coarse.replace (subset_union_left.trans h) y q
  have hs : Wave.restrictBits subset_union_left (Wave.restrictBits h q') = y :=
    Edge.Coarse.replace_restrict (subset_union_left.trans h) y q
  have ht' := ((Wave.rest_iff hd (subset_union_right.trans h) rfl q' q).mp
    (Edge.Coarse.replace_rest (subset_union_left.trans h) y q)).1
  have ht : Wave.restrictBits subset_union_right (Wave.restrictBits h q') =
      Wave.restrictBits subset_union_right a := ht'.trans
    (congrArg (Wave.restrictBits subset_union_right) hq)
  constructor
  · intro he
    exact ⟨(congrArg (Wave.restrictBits subset_union_left) he).symm.trans hs,
      ht.symm.trans (congrArg (Wave.restrictBits subset_union_right) he)⟩
  · rintro ⟨h₁,h₂⟩
    exact (split hd rfl).injective (Prod.ext (hs.trans h₁.symm) (ht.trans h₂))

theorem finite_single_entry (hd : Disjoint s t) (h : s ∪ t ⊆ Patch.total p)
    (x y : Row s) (a b : Row (s ∪ t)) :
    ⟪Plane.sampleAtom p a, Edge.Coarse.act s (Matrix.single x y 1) p (Plane.sampleAtom p b)⟫_ℂ =
      if Wave.restrictBits subset_union_left a = x ∧ Wave.restrictBits subset_union_left b = y ∧
          Wave.restrictBits subset_union_right a = Wave.restrictBits subset_union_right b then
        (reduction (data (sample p.2.1)) (s ∪ t) (Patch.total p \ (s ∪ t)) a b : ℂ)
      else 0 := by
  classical
  let hs : s ⊆ Patch.total p := subset_union_left.trans h
  let S := Wave.onRegion hs (Matrix.single x y 1)
  let Q := Wave.restrictBits subset_union_left a = x ∧
    Wave.restrictBits subset_union_left b = y ∧
      Wave.restrictBits subset_union_right a = Wave.restrictBits subset_union_right b
  have hpoint (q : Row (Patch.total p)) :
      ⟪(Plane.sampleAtom p a).ofLp q, (S (Plane.sampleAtom p b)).ofLp q⟫_ℂ =
        if Q then ⟪(Plane.sampleAtom p a).ofLp q, (S (Wave.state.val p)).ofLp q⟫_ℂ else 0 := by
    by_cases hqa : Wave.restrictBits h q = a
    · have he : Wave.restrictBits hs q = Wave.restrictBits subset_union_left a :=
        congrArg (Wave.restrictBits subset_union_left) hqa
      by_cases hqx : Wave.restrictBits hs q = x
      · have hr : Wave.restrictBits h (Edge.Coarse.replace hs y q) = b ↔ Q :=
          (replace_test hd h y a b q hqa).trans
            (and_iff_right (he.symm.trans hqx)).symm
        by_cases hQ : Q
        · rw [ite_eq_left hQ]
          congr 1
          simp only [S, Edge.Coarse.single_coord, hqx, ite_true,
            sample_coord h, ite_eq_left (hr.mpr hQ)]
        · simp only [S, Edge.Coarse.single_coord, hqx, ite_true, sample_coord h,
            ite_eq_right (fun h => hQ (hr.mp h)), inner_zero_right, ite_eq_right hQ]
      · have hn : ¬ Q := fun hQ => hqx (he.trans hQ.1)
        simp only [S, Edge.Coarse.single_coord, ite_eq_right hqx, inner_zero_right,
          ite_eq_right hn]
    · simp only [sample_coord h, ite_eq_right hqa, inner_zero_left, ite_self]
  rw [Edge.Coarse.act_of_subset _ hs]
  change ⟪Plane.sampleAtom p a, S (Plane.sampleAtom p b)⟫_ℂ =
    if Q then (_ : ℂ) else 0
  by_cases hQ : Q
  · rw [ite_eq_left hQ]
    have hpair : ⟪Plane.sampleAtom p a, S (Plane.sampleAtom p b)⟫_ℂ =
        ⟪Plane.sampleAtom p a, S (Wave.state.val p)⟫_ℂ := by
      rw [PiLp.inner_apply,PiLp.inner_apply]
      exact Finset.sum_congr rfl fun q _ => (hpoint q).trans (ite_eq_left hQ)
    let z := Wave.restrictBits subset_union_right a
    have ha : a = Edge.Coarse.join hd x z := by
      apply (split hd rfl).injective
      rw [(split hd rfl).apply_symm_apply]
      exact Prod.ext hQ.1 rfl
    have hb : b = Edge.Coarse.join hd y z := by
      apply (split hd rfl).injective
      rw [(split hd rfl).apply_symm_apply]
      exact Prod.ext hQ.2.1 hQ.2.2.symm
    rw [hpair,ha,hb]
    exact Edge.Coarse.single_inner hd h x y z
  · rw [ite_eq_right hQ,PiLp.inner_apply]
    exact Finset.sum_eq_zero fun q _ => (hpoint q).trans (ite_eq_right hQ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
