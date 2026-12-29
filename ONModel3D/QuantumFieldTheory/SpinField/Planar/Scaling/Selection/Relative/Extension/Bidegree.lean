module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Trace

/-! On a transverse family, retain every coefficient before the force
first appears. Interpolation in the common diagonal parameter separates
the transverse degree without differentiating the unknown germs. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open PowerSeries Filter Topology Selection.Terminal Selection.Valuation Selection.Projection

variable {ι α : Type} [Fintype ι] {F : ι → Formal ι} {T : Observation ι α}
    {z : α} {p : Formal ι} {n : ℕ}

def Agrees (F : ι → Formal ι) (T : Observation ι α) (z : α) (p : Formal ι) : Prop :=
  ∀ b : Arc ι, IsLocalHom b → ∀ n : ℕ,
    (∀ i, ∀ l ≤ n, coeff l (b (F i)) = 0) → coeff n (T.lift b z) = coeff n (b p)

theorem Agrees.bidegree (hp : Agrees F T z p) {a : Arc ι} {A : Surface ι}
    (ha : IsLocalHom a) (hA : ∀ x, constantCoeff (A x) = a x)
    (hf : ∀ i, ∀ l ≤ n, coeff l (A (F i)) = 0) :
    coeff n (T.series A terminalRatio z) = coeff n (A p) := by
  apply PowerSeries.ext
  intro k
  apply tendsto_nhds_unique (Rank.series_limit T A z n k)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (k+1)] with N hN
  symm
  apply extract (N := N)
  intro c
  let b := (diagonal N c).comp A
  have hb (i : ι) (l : ℕ) (hl : l ≤ (N+1)*n+k) : coeff l (b (F i)) = 0 := by
    refine zero_before (j := n) (k := k+1) (p := A (F i))
      (fun r hr => hf i r hr.le) (fun r _ => ?_) hN (by omega) c
    rw [hf _ n le_rfl,map_zero]
  have he := congrFun ((T.diagonal_controlled A N c).unique (T.controlled b)) z
  exact (congrArg (coeff _) he).trans (hp b (local_diagonal a ha A hA N c) _ hb)

theorem Agrees.transverse (hp : Agrees F T z p) (ht : T.AnalyticTrace F) (n : ℕ) :
    ∃ P : AnalyticDirection ι n, ∀ a : Arc ι, IsLocalHom a → ∀ v : ι × Fin n → Series,
      let u := MvPolynomial.eval₂Hom a.toRingHom v
      (∀ i, ∀ j ≤ n, u (coefficientPolynomial n j (F i)) = 0) →
        u (coefficientPolynomial n n p) = u (MvPolynomial.map (inclusion ι) P) := by
  choose g hg using ht
  refine ⟨T.polynomial g n n z,fun a ha v hF => ?_⟩
  obtain ⟨A,hA,hd,h⟩ := path a v
  have hf (i : ι) (j : ℕ) (hj : j ≤ n) : coeff j (A (F i)) = 0 :=
    (h (F i) j).trans (hF i j hj)
  have h₀ (i : ι) : a (F i) = 0 := by
    rw [← hA,← coeff_zero_eq_constantCoeff_apply,hf i 0 (Nat.zero_le n)]
  have hb (w : α) : constantCoeff (T.series A terminalRatio w) = a (inclusion ι (g w)) :=
    (congrFun ((T.base A a hA).unique (T.controlled a)) w).trans (hg w a ha h₀)
  exact (h p n).symm.trans ((hp.bidegree ha hA hf).symm.trans
    (T.evaluate g a v hb (T.transverse A v hd) z n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
