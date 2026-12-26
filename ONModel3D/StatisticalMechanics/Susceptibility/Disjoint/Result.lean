module

public import ONModel3D.StatisticalMechanics.Susceptibility.Disjoint.Assembly
public import ONModel3D.StatisticalMechanics.Susceptibility.Leg.Result

/-! The product lower bound for the angular pressure, tile (4), for
arbitrary pairwise disjoint patches with common height difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Disjoint

open FixedCenter.Large

variable {N : ℕ+} {i j : Fin N}

theorem lower {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V]
    {u v : E → V} {α : E → ℝ} {R : ℕ} (P : I → Board.Patch u v α R)
    (hd : ∀ x y, x ≠ y → _root_.Disjoint (P x).sites (P y).sites)
    (hR : 0 < R) (hij : i ≠ j) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    {h : ℝ} (hh : 0 < h) (t : ℝ) (σ : V → Spin N) :
    ((h ^ 2 / 4) * Real.exp (|t| * R)) ^ Fintype.card I * Real.exp (-(h * Fintype.card V)) *
      (∏ x, (P x).read i j J σ) ≤
        Plane.localRatio i j u v J (fun _ => h) (fun e => t * α e) σ :=
  lower_of_local P hd hJ hh.le t σ fun x => Leg.lower (P x) hR hij hJ hh t σ

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Disjoint
end
