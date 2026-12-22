module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Cut
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue

/-! Retain the actual finite-volume characteristic function in the
copy carrying the weak leg. Labels are pulled back from lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak

open Bridge.Arm StatisticalMechanics.PhaseDiagram XY
open Dipole.Label (cut cut_bound leg_cut label_remove labels_append)

structure State where
  read : Charge Site → ℝ
  one : read 1 = 1
  nonneg : ∀ p, 0 ≤ read p
  inv : ∀ p, read p⁻¹ = read p
  ginibre : ∀ p r, 2 * read p * read r ≤ read (p*r) + read (p/r)
  leg : ∀ p r a L T, p/r = evaluation a * labels L / labels T →
    read p * read r ≤ legSum T (fun c => read (p * evaluation c / evaluation a) *
      read (r * evaluation a / evaluation c))

namespace State

def ofGraph {I E : Type} [Fintype I] [Fintype E] (g : Bridge.Graph I E)
    (q : I → ℝ) (f : Site → I) : State where
  read p := fourier g.charge (g.weaken q) (relabel f p)
  one := by rw [map_one,XY.fourier_one]
  nonneg _ := fourier_nonneg _ (g.weaken_nonneg q) _
  inv _ := by rw [map_inv,Current.fourier_inv]
  ginibre p r := by
    have h := Current.fourier_product_lower g.charge (g.weaken_nonneg q) (relabel f p) (relabel f r)
    rw [Current.fourier_product] at h
    rw [map_mul,map_div]
    linarith only [h]
  leg p r a L T he := by
    have h := fourier_leg g (g.weaken_nonneg q) (relabel f p) (relabel f r)
      (f a) (L.map f) (T.map f) (by rw [← map_div,he,map_div,map_mul,
        relabel_evaluation,relabel_labels,relabel_labels])
    simpa only [legSum_map,map_div,map_mul,relabel_evaluation] using h

variable (J : State)

def pair (x y : Site) := J.read (evaluation x / evaluation y)

def visit (x w t : Site) := J.read (evaluation x ^ 2 / (evaluation w * evaluation t))

theorem pair_comm (x y : Site) : J.pair x y = J.pair y x := by
  rw [pair,pair,← J.inv,inv_div]

theorem visit_comm (x w t : Site) : J.visit x w t = J.visit x t w := by
  rw [visit,visit,mul_comm]

theorem plain (z : Charge Site) (a : Site) (P N : List Site)
    (h : z = evaluation a * labels P / labels N) :
    J.read z ≤ cut N (fun b T => J.read (labels P / labels T) * J.pair a b) := by
  have hh := J.leg z 1 a P N (by rwa [div_one])
  rw [J.one,mul_one,leg_cut] at hh
  refine hh.trans_eq (Dipole.Label.cut_congr (fun b T hb => ?_))
  rw [one_mul,h,label_remove hb,pair]
  congr 2
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

end State

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak
end
