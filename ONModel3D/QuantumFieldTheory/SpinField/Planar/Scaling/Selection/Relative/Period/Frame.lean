module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Exponential

/-! Compare the measured discrete period with the letter Jacobian.
Only the direction of the intrinsic Euler velocity is normalized
beyond order zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Terminal Measured Selection.Valuation
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)

variable {ι α : Type} [Fintype ι] [DecidableEq ι]
    {F : ι → MvPowerSeries ι ℝ} {n M : ℕ}
    {ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n}
    {D H : Operator ι n} {v : Column ι n}

def position (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) : Column ι n :=
  fun i => (ψ (read F M (MvPowerSeries.X i))).val

structure Frame (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (D : Operator ι n)
    (K : ι → Column ι n) : Prop where
  base : ∀ j i, Jet.constant ℂ n (K j i) = if j = i then 1 else 0
  period : ∀ j, ∑ i, Axis.derivative ψ j i • K i = D (K j)
  velocity : columns K (fun i => euler n (position ψ i)) = fun i => euler n (position ψ i)

variable {K : ι → Column ι n} {T : Observation ι α} {y : α → Jet ℂ n}

theorem Frame.initial (h : Frame ψ (generator T y) K) (he : Equation T (position ψ) y)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (i j : ι) : T.seed (T.shift (T.row i) j) = 0 := by
  have hc (l) : Jet.constant ℂ n (y (T.shift (T.row i) l)) = T.seed (T.shift (T.row i) l) :=
    (he _).1
  have hh := congrArg (Jet.constant ℂ n) (congrFun (h.period j).symm i)
  change Jet.constant ℂ n (columns _ (K j) i) = _ at hh
  rw [columns_apply,Finset.sum_apply] at hh
  simpa [map_sum,map_mul,h.base,hc,ite_mul,Axis.constant_derivative ψ hd] using hh

omit [DecidableEq ι] in
theorem tangent {G : ι → MvPowerSeries ι ℂ} {a : Arc ι} (ha : IsLocalHom a)
    (hz : ∀ i, reduction n (a (G i)) = 0)
    (hd : Infinitesimal D) (hh : Infinitesimal (H-1))
    (hv : TopLayer (H (velocityJet n a) - velocityJet n a))
    (hi : ∀ w, H (linearization G a n w) = D (H w)) :
    log D (velocityJet n a) = D (velocityJet n a) := by
  have ht : TopLayer (linearization G a n (velocityJet n a)) := by
    rw [← rate_force G a ha]
    exact rate_top fun i l hl => (reduction_zero _ _).mp (hz i) l (Nat.le_of_lt_succ hl)
  have h₁ := hd.kills hv
  rw [map_sub,sub_eq_zero] at h₁
  have h₂ := hh.kills ht
  rw [LinearMap.sub_apply,one_apply_eq_self,sub_eq_zero,hi,h₁] at h₂
  exact log_apply (by rw [h₂]; exact hd.kills ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
