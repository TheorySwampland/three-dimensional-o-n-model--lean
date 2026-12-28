module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Rank.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Representative

/-! Compatibility on finite stationary jets fixes the linear part of
every high-power perturbation up to, but excluding, the first nonzero
transverse order of the force. No assertion is needed for small powers. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear

open PowerSeries Selection.Terminal Selection.Rank Selection.Branch Selection.Valuation Filter Topology

variable {ι α : Type} [Fintype ι] {T : Observation ι α} {F : ι → MvPowerSeries ι ℂ}

def JetReading (F : ι → MvPowerSeries ι ℂ) (T : Observation ι α) : Prop :=
  ∀ z : α, ∃ p, ∀ b : Arc ι, IsLocalHom b → ∀ n : ℕ,
    (∀ i, ∀ l ≤ n, coeff l (b (F i)) = 0) → coeff n (T.lift b z) = coeff n (b p)

theorem JetReading.finite (h : JetReading F T) (z : α) :
    FiniteReading F (fun a => T.lift a z) := by
  obtain ⟨p,hp⟩ := h z
  exact fun _ => ⟨p,fun b => congrArg _ (PowerSeries.ext fun n =>
    (hp b.val b.property.1 n (fun i _ _ => by rw [b.property.2 i,map_zero])).symm)⟩

variable {a : Arc ι} {A : Surface ι} {k : ℕ}

theorem first_force (hr : Reads F T.response) (ha : IsLocalHom a)
    (hf : ∀ i, a (F i) = 0) (hA : ∀ x, constantCoeff (A x) = a x)
    (h : ∀ i, ∀ l < k, coeff l (coeff 1 (T.series A terminalRatio (T.row i))) = 0) :
    ∀ i, ∀ l < k, coeff l (coeff 1 (A (F i))) = 0 := by
  have ht := T.restricts (G := T.response)
    fun b _ => ⟨T.lift b,T.controlled b,fun _ => rfl⟩
  have hc : Comparison (fun i => A (F i)) (fun N => T.system.output A (ratio N)) := by
    intro N c
    have hl := local_diagonal a ha A hA N c
    simp only [ht A N c hl]
    exact hr _ hl
  have h0 (i j) (hj : j < 1) : coeff j (A (F i)) = 0 := by
    rw [Nat.lt_one_iff.mp hj,coeff_zero_eq_constantCoeff_apply,hA,hf]
  intro i l hl
  induction l using Nat.strong_induction_on generalizing i with
  | ind l ih =>
    rw [hc.first (T.system.limit A) h0 (fun r d hd => ih d hd r (hd.trans hl)) i]
    exact h i l hl

theorem stable_linear (hj : JetReading F T) (ha : IsLocalHom a)
    (hf : ∀ i, a (F i) = 0) (hA : ∀ x, constantCoeff (A x) = a x)
    (h : ∀ i, ∀ l < k, coeff l (coeff 1 (A (F i))) = 0)
    (z : α) {l N : ℕ} (hl : l < k) (hN : k ≤ N) :
    coeff l (coeff 1 (T.series A (ratio N) z)) =
      coeff l (coeff 1 (T.series A terminalRatio z)) := by
  obtain ⟨p,hp⟩ := hj z
  have hr (M : ℕ) (hm : k ≤ M) :
      coeff l (coeff 1 (T.series A (ratio M) z)) = coeff l (coeff 1 (A p)) := by
    apply extract (N := M)
    intro c
    let b := (diagonal M c).comp A
    have hb := local_diagonal a ha A hA M c
    have hs (i d) (hd : d ≤ (M+1)*1+l) : coeff d (b (F i)) = 0 := by
      refine zero_before (j := 1) (k := k) (p := A (F i)) ?_ (h i) hm (by omega) c
      intro j hj
      rw [Nat.lt_one_iff.mp hj,coeff_zero_eq_constantCoeff_apply,hA,hf]
    have he := congrFun ((T.diagonal_controlled A M c).unique (T.controlled b)) z
    exact (congrArg (coeff _) he).trans (hp b hb _ hs)
  rw [hr N hN]
  apply tendsto_nhds_unique _ (series_limit T A z 1 l)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with M hm
  exact (hr M hm).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Linear
