module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Count
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Divergence

/-! Identify the character condition in the orientation count with the
integer divergence used in `switch/identity.md` (1). The chosen signs
agree with the current arrows of the residual XY graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation

open StatisticalMechanics.PhaseDiagram XY
open scoped Classical

variable {I : Type} [DecidableEq I]

/-- Outgoing minus incoming multiplicity at one site. A true bit
carries the character of the left endpoint divided by the right one,
so that it consumes the positive leg at the right endpoint. -/
def divergence (l : List (I × I)) (t : Fin l.length → Bool) (x : I) : ℤ :=
  ∑ i, if t i then leg x (l.get i).2 - leg x (l.get i).1
    else leg x (l.get i).1 - leg x (l.get i).2

theorem internal_single (l : List (I × I)) (t : Fin l.length → Bool) (x : I) (z : Circle) :
    internal l t (Pi.mulSingle x z) = z ^ (-divergence l t x) := by
  induction l with
  | nil => simp [internal,divergence]
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨⟨d,s⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (l.length+1) => Bool)).surjective t
    rw [Fin.consEquiv_apply,internal_cons]
    have he : divergence ((u,v)::l) (Fin.cons d s) x =
        (if d then leg x v - leg x u else leg x u - leg x v) + divergence l s x := by
      rw [divergence]
      erw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rfl
    rw [he,neg_add,zpow_add]
    cases d
    · change evaluation v (Pi.mulSingle x z) / evaluation u (Pi.mulSingle x z) *
        internal l s (Pi.mulSingle x z) = z ^ (-(leg x u - leg x v)) * _
      rw [evaluation_single,evaluation_single,ih,neg_sub,zpow_sub,div_eq_mul_inv]
    · change evaluation u (Pi.mulSingle x z) / evaluation v (Pi.mulSingle x z) *
        internal l s (Pi.mulSingle x z) = z ^ (-(leg x v - leg x u)) * _
      rw [evaluation_single,evaluation_single,ih,neg_sub,zpow_sub,div_eq_mul_inv]

variable [Fintype I]

theorem balanced_iff (l : List (I × I)) (q : I → ℤ) (t : Fin l.length → Bool) :
    Current.integerCharge q * internal l t = 1 ↔ divergence l t = q := by
  have hs (x : I) : AtSite x (Current.integerCharge q * internal l t)
      (q x - divergence l t x) := by
    intro z
    change Current.integerCharge q (Pi.mulSingle x z) * internal l t (Pi.mulSingle x z) = _
    rw [Current.integerCharge_mulSingle,internal_single,sub_eq_add_neg,zpow_add]
  constructor
  · intro h
    funext x
    exact (sub_eq_zero.mp (AtSite.zero _ _ _ (hs x) h)).symm
  · intro h
    apply DFunLike.ext
    intro y
    change (Current.integerCharge q * internal l t) y = 1
    rw [← Finset.univ_prod_mulSingle y,map_prod]
    exact Finset.prod_eq_one fun i _ => by rw [hs i,h,sub_self,zpow_zero]

theorem count_divergence (l : List (I × I)) (q : I → ℤ) :
    count l (Current.integerCharge q) =
      (Finset.univ.filter fun t => divergence l t = q).card := by
  unfold count
  exact congrArg Finset.card (Finset.filter_congr fun t _ => balanced_iff l q t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation
end
