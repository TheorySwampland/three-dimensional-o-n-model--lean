module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Cut
public import UniqueCFT.Conformal.Modular.Inclusion.Cut

/-! Keep the canonical modular boosts and mirror when the units are changed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G}

def ground (G : Ground H) (s : ℝ) : Ground H where
  net := units G.net s
  vacuum := G.vacuum
  cyclic := cyclic G.cyclic s
  locality := local_net G.locality s

theorem base_mirror (G : Ground H) (s : ℝ) :
    UniqueCFT.Modular.Inclusion.mirror (ground G s).base =
      UniqueCFT.Modular.Inclusion.mirror G.base := by
  have hh {A B : VonNeumannAlgebra H} (hAB : A = B)
      (hA : StandardAt A G.vacuum) (hB : StandardAt B G.vacuum) :
      UniqueCFT.Modular.Inclusion.mirror hA = UniqueCFT.Modular.Inclusion.mirror hB := by
    subst B
    rfl
  exact hh (base G.net s) _ _

def kinematics (K : Kinematics G) (s : ℝ) : Kinematics (ground G s) where
  weyl := weyl K.weyl s
  vacuum_weyl := (system K.system s).vacuum_weyl
  vacuum_vertical := (system K.system s).vacuum_vertical
  weyl_image := (system K.system s).weyl_image
  vertical_image := (system K.system s).vertical_image
  boost_image := (system K.system s).boost_image
  boost_weyl := (system K.system s).boost_weyl
  boost_vertical := (system K.system s).boost_vertical
  mirror_image U hu := by
    rw [base_mirror]
    change (UniqueCFT.Modular.Inclusion.mirror G.base).image ((units G.net s).alg U) =
      (units G.net s).alg _
    rw [alg,alg,K.mirror_image _ (hu.smul₀ (exp_pos s).ne'),reflected]

def cutData (D : CutData K.system) (s : ℝ) : CutData (kinematics K s).system :=
  (kinematics K s).cutData (translation D.translation s) (covariant D.covariant s)
    (cuts D s).plane

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
