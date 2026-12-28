module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal
public import UniqueCFT.Analysis.Rigidity.Gradient.Chain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Lift

/-! A centered formal arc is given by substitution of its coordinates.
Apply the chain rule on the full arc before passing to any of its
finite stationary quotients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open PowerSeries Selection.Valuation
open UniqueCFT.Rigidity.Arc (Jet)
open UniqueCFT.Rigidity.Gradient (pderiv_subst)

variable {ι : Type}

def readJet (n : ℕ) : Series →ₐ[ℂ] Jet ℂ n :=
  { reduction n with
    commutes' := fun c => by
      change reduction n (algebraMap ℂ Series c) = _
      rw [← C_eq_algebraMap,reduction_apply,trunc_C,Jet.mk_C] }

theorem readJet_local (n : ℕ) : IsLocalHom (readJet n) := by
  constructor
  intro x hx
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,← constant_reduction n]
  exact Jet.isUnit_iff.mp hx

theorem centered_coordinate (a : Arc ι) (ha : IsLocalHom a) (i : ι) :
    constantCoeff (a (MvPowerSeries.X i)) = 0 := by
  by_contra hn
  have hu := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)
  have h := isUnit_of_map_unit a _ hu
  rw [MvPowerSeries.isUnit_iff_constantCoeff,MvPowerSeries.constantCoeff_X] at h
  exact not_isUnit_zero h

variable [Fintype ι]

theorem arc_subst (a : Arc ι) (ha : IsLocalHom a) (p : MvPowerSeries ι ℂ) :
    a p = MvPowerSeries.subst (fun i => a (MvPowerSeries.X i)) p := by
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero (centered_coordinate a ha)
  let b : Arc ι := MvPowerSeries.substAlgHom hs
  have hb : IsLocalHom b := by
    constructor
    intro x hx
    rw [MvPowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    intro hz
    have he : constantCoeff (b x) = 0 := by
      unfold b
      rw [MvPowerSeries.substAlgHom_apply]
      exact MvPowerSeries.constantCoeff_subst_eq_zero hs (centered_coordinate a ha) hz
    exact (hx.map constantCoeff).ne_zero he
  apply Probe.reduction_ext
  intro n
  have hl := readJet_local n
  have he : (readJet n).comp a = (readJet n).comp b :=
    jet_ext ⟨fun x hx => isUnit_of_map_unit a x (isUnit_of_map_unit (readJet n) _ hx)⟩
      ⟨fun x hx => isUnit_of_map_unit b x (isUnit_of_map_unit (readJet n) _ hx)⟩
      (fun i => congrArg (readJet n) (MvPowerSeries.substAlgHom_X hs i).symm)
  rw [← MvPowerSeries.substAlgHom_apply hs]
  exact DFunLike.congr_fun he p

theorem derivative_arc (a : Arc ι) (ha : IsLocalHom a) (p : MvPowerSeries ι ℂ) :
    derivative (a p) = ∑ j, a (MvPowerSeries.pderiv j p) *
      derivative (a (MvPowerSeries.X j)) := by
  rw [arc_subst a ha p]
  exact (pderiv_subst (centered_coordinate a ha) () p).trans
    (Finset.sum_congr rfl fun i _ => by
      rw [← arc_subst a ha]
      rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
